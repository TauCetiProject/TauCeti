/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Signs and isotropic vectors of a framed hermitian space

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`). If a left-invertible `k ∈ M_{n×p}(E)` is isotropic,
`k* J k = 0`, then each sign `±1` occurs at least `p` times in `s`
(`TauCeti.FramedHermitianSpace.card_le_card_preimage_of_isotropic`).

At any infinite place `w`, the frame `x_w` carries `J` to `diag(s)`
(`TauCeti.FramedHermitianSpace.map_star_mul_gram_mul_fst`), so `x_w⁻¹ k` is a
left-invertible complex matrix isotropic for `diag(s)`, and
`TauCeti.card_le_card_preimage_of_leftInv_of_isotropic` applies.

In particular, if all signs agree then `J` has no nonzero isotropic vector over `E`
(`TauCeti.FramedHermitianSpace.eq_zero_of_forall_sign_eq_of_isotropic`). This is used to show that
every Lagrangian of `V ⊕ V⁻` is then the graph of a rational isometry of `V`.

## Attribution

The sign count is the one in the splitting of a space along an isotropic frame, and follows
`New.Space.card_le_card_preimage_of_isotropic` in `src/Lib/Adelic/Witt/IwasawaDecomposition.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

The anisotropy for equal signs is `New.Space.eq_zero_of_isotropic_of_definite` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`, used in the definite branch of
`New.SiegelWeil.mul_eq_zero_of_zeroTerm_ne_zero` in `src/Lib/SiegelWeil/RallisInner/Doubling.lean`,
of https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
descended from grh-lean). Here it is deduced from the sign count.
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped ComplexOrder

namespace TauCeti.FramedHermitianSpace

variable {E ι p : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype p] [DecidableEq p]

open scoped Classical in
/-- **Sign count of an isotropic frame.** If `k ∈ M_{n×p}(E)` is left invertible and isotropic
for the Gram matrix of a space with an adelic frame of signs `s`, then each sign `ε` occurs at
least `p` times in `s`. -/
theorem card_le_card_preimage_of_isotropic {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    {k : Matrix ι p E} (hk : ∃ L : Matrix p ι E, L * k = 1) (hiso : kᴴ * V.gram * k = 0)
    (ε : ℤˣ) : Fintype.card p ≤ Fintype.card (s ⁻¹' {ε}) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  -- The frame read in `ℂ` at `w`.
  let g : GL ι ℂ := GeneralLinearGroup.map (infiniteAdeleToComplex E w) V.frame.1
  have hfr : star (g : Matrix ι ι ℂ) * V.gram.map w.embedding * g =
      diagonal fun i ↦ ((s i : ℤ) : ℂ) := by
    simpa only [g, GeneralLinearGroup.map, RingHom.toMonoidHom_eq_coe, Units.coe_map,
      MonoidHom.coe_ofClass, RingHom.mapMatrix_apply] using V.map_star_mul_gram_mul_fst w
  refine card_le_card_preimage_of_leftInv_of_isotropic
    (X := (g : Matrix ι ι ℂ)⁻¹ * k.map w.embedding) ?_ ?_ ε
  · rw [← coe_units_inv]
    exact mem_unimodularFrames_iff.mp (mul_mem_unimodularFrames g⁻¹
      (w.embedding.map_mem_unimodularFrames (mem_unimodularFrames_iff.mpr hk)))
  · -- The frame equation at `w` turns the `diag(s)`-pairing into the `J_w`-pairing.
    rw [conjTranspose_inv_mul_mul_mul_inv_mul hfr,
      conjTranspose_map_mul_mul (NumberField.IsCMField.complexEmbedding_complexConj E w.embedding),
      hiso, Matrix.map_zero _ (map_zero _)]

/-- **The Gram form of a space whose signs all agree is anisotropic over `E`.** If all signs of
`s` are equal, a vector `x ∈ E^n` with `x* J x = 0` is zero. -/
theorem eq_zero_of_forall_sign_eq_of_isotropic {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (hs : ∀ i j, s i = s j) {x : ι → E} (hx : star x ⬝ᵥ V.gram *ᵥ x = 0) : x = 0 := by
  classical
  by_contra h
  -- The one-column frame `x` is isotropic, so both signs occur in `s`.
  have hcard := V.card_le_card_preimage_of_isotropic (k := replicateCol Unit x)
    (mem_unimodularFrames_iff.1 (mem_unimodularFrames_iff_injective_mulVecLin.2
      (mulVec_replicateCol_injective_iff.2 h)))
    (conjTranspose_replicateCol_mul_mul_replicateCol_eq_zero_iff.2 hx)
  have hsign (ε : ℤˣ) : ∃ i, s i = ε := by
    obtain ⟨i, hi⟩ := Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le (hcard ε))
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hsign 1
  obtain ⟨j, hj⟩ := hsign (-1)
  exact absurd (hi.symm.trans ((hs i j).trans hj)) (by decide)

end TauCeti.FramedHermitianSpace
