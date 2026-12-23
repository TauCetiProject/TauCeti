/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Iwasawa
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralWitt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
import TauCeti.Order.Preorder.Finite

/-!
# The Iwasawa decomposition of the finite adelic unitary group

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `Ô`
its integral finite adeles, `G_f = U(1_n)(𝔸_f)` the finite adelic unitary group and
`K₀ = G_f ∩ GL_n(Ô)` its integral subgroup (`TauCeti.integralAdelicUnitaryGroup`). Let `S` be an
isotropic splitting (`TauCeti.IsotropicSplitting`) of the standard form `1_n` over `𝔸_f` along
`p`, with isotropic frame `k` and core Gram matrix `A₀`, for instance the finite adelic frames
`TauCeti.IsotropicSplitting.finiteSplitting` of a rational splitting. This file proves the finite
component of the Iwasawa decomposition `G = P K_max`: for every ranking `wt` of the frame by a
preorder and every `g ∈ G_f` there is `κ ∈ K₀` such that `g κ k = k b` with `b ∈ GL_p(𝔸_f)` block
upper triangular for `wt`. Given moreover a unit `j` of `𝔸_f` with `star j = -j`, which the
unipotent elements `n(c, z)` of `S` depend on, `g κ = n(c, z) m(b, g₀)` is a unipotent element
times the Levi element `m(b, g₀)`, whose components are the same `b` and some `g₀` in the unitary
group of the core form `A₀`.

## Main results

* `TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`: the Iwasawa
  decomposition at the finite places, `g κ k = k b` with `κ ∈ K₀` and `b` block triangular.
* `TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_eq_unipotent_mul_levi`:
  for a unit `j` with `star j = -j`, the same with `g κ = n(c, z) m(b, g₀)`, where `b` is block
  triangular for `wt` and `g₀` lies in the unitary group of `A₀`.
* `TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul_toBlocks`:
  the Iwasawa decomposition along the flag `k_A ⊂ (k_A, k)` of the finite adelic frames of
  rational splittings `A` and `C` with `C.k = (k_A, k)`.
* `TauCeti.IsotropicSplitting.mem_range_integralGL_of_mul_k_eq_k_mul`: if the frames `k` and `l`
  of `S` are integral, an element `κ ∈ GL_n(Ô)` with `κ k = k a` has `a ∈ GL_p(Ô)`. As
  `K₀ ⊆ GL_n(Ô)`, in the Iwasawa decomposition `b` is unique up to right multiplication by
  `GL_p(Ô)`.

## Method

The first statement is the abstract Witt-to-Iwasawa factorization
`TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`, with the primitive frames as
distinguished class and the block triangular group of a ranking `r : p → ℕ` that strictly
increases along `wt` (`TauCeti.exists_injective_nat_lt_of_apply_lt`); triangularity for `r`
implies it for `wt`. A left invertible frame is made primitive by a block triangular change of
basis since `Ô ⊆ 𝔸_f` is a valuation pair
(`Subring.IsValuationPair.exists_blockTriangular_mul_eq_map`), and two isotropic primitive frames
are carried to each other by `K₀` by Witt's theorem over `Ô`
(`TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq`, Gram matrix `0`). The second is then the
Levi decomposition `TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`.

## Provenance

The finite component of `New.Space.Splitting.exists_mem_maxCompact_actsOnFrame` and
`New.Space.Splitting.iwasawa` in `src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here the finite places are treated on their own, for any isotropic splitting of `1_n`
over `𝔸_f`.

`TauCeti.IsotropicSplitting.mem_integralAdeles_of_mul_k_eq_k_mul` is adapted from
`New.Exchange.isIntMatrix_closureIntegers_of_actsOnFrame` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from grh-lean), where integrality is asked at a set of places and the frames are those of
a base-adapted splitting.

`TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul_toBlocks` is
adapted from `New.Exchange.exists_mem_stdLevel_actsOnFrame_fromBlocks` in the same file of
leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0), where the flag is that
of a base-adapted splitting; here `C` is any splitting with frame `(k_A, k)`.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.
* U. A. First, *Witt's extension theorem for quadratic spaces over semiperfect rings*, J. Pure
  Appl. Algebra 219 (2015), Corollary 4.9.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open IsDedekindDomain FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p α : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] [Preorder α]
  {A₀ : Matrix n₀ n₀ 𝔸ᶠ[E]}

/-- **The Iwasawa decomposition at the finite places.** Let `E` contain a primitive fourth and a
primitive seventh root of unity, and let `S` be an isotropic splitting of `1_n` over `𝔸_f` with
isotropic frame `k`. For every ranking `wt` of the frame by a preorder and every `g ∈ G_f` there
is `κ ∈ K₀` such that `g κ k = k b` for some `b ∈ GL_p(𝔸_f)` block upper triangular for `wt`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (S : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) A₀ p) (wt : p → α)
    (g : finiteAdelicUnitaryGroup E n) :
    ∃ κ ∈ integralAdelicUnitaryGroup E n,
      ∃ b : GL p 𝔸ᶠ[E], (b : Matrix p p 𝔸ᶠ[E]).BlockTriangular wt ∧
      (((g * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * S.k =
        S.k * (b : Matrix p p 𝔸ᶠ[E]) := by
  set Ô := integralAdeles (𝓞 E) E
  set e := MulEquiv.subgroupCongr (unitaryGroupOf_one (R := 𝔸ᶠ[E]) (n := n))
  -- `e` and its inverse do not change the underlying element of `GL n 𝔸ᶠ[E]`.
  have he (x) : ((e x : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) = x :=
    MulEquiv.subgroupCongr_apply _ x
  have he' (x) : ((e.symm x : unitaryGroupOf (1 : Matrix n n 𝔸ᶠ[E])) : GL n 𝔸ᶠ[E]) = x :=
    MulEquiv.subgroupCongr_symm_apply _ x
  -- The distinguished frames are the primitive ones, the compact set is `K₀`, and `b` is block
  -- triangular for a refinement `r : p → ℕ` of `wt`.
  obtain ⟨r, -, hr⟩ := TauCeti.exists_injective_nat_lt_of_apply_lt wt
  let P : Matrix n p 𝔸ᶠ[E] → Prop := fun X ↦ ∃ (Y : Matrix n p Ô) (M : Matrix p n Ô),
    M * Y = 1 ∧ X = Y.map Subtype.val
  let C : Set (unitaryGroupOf (1 : Matrix n n 𝔸ᶠ[E])) :=
    {κ | e κ ∈ integralAdelicUnitaryGroup E n}
  have hB {X : Matrix n p 𝔸ᶠ[E]} (hX : ∃ L : Matrix p n 𝔸ᶠ[E], L * X = 1) :
      ∃ b ∈ blockTriangularGroup 𝔸ᶠ[E] r, P (X * (b : Matrix p p 𝔸ᶠ[E])) :=
    let ⟨_, hL⟩ := hX
    let ⟨b, hb, hP⟩ :=
      (isValuationPair_integralAdeles (𝓞 E) E).exists_blockTriangular_mul_eq_map r hL
    ⟨b, mem_blockTriangularGroup_iff.mpr hb, hP⟩
  -- The Gram matrix of `Y` over `Ô`, mapped to `𝔸ᶠ[E]`, is that of the mapped frame.
  -- The ring homomorphism `Ô.val` is `Subtype.val` on elements, by definition.
  have hgram (Y : Matrix n p Ô) :
      (Y.map Subtype.val)ᴴ * Y.map Subtype.val = (Yᴴ * Y).map Subtype.val := by
    have h := conjTranspose_map_mul_mul (f := (Ô.val : Ô →+* 𝔸ᶠ[E]))
      (fun a ↦ NumberField.IsCMField.coe_star_integralAdeles a) 1 Y Y
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_one] at h
    exact h
  have hWitt {X Y : Matrix n p 𝔸ᶠ[E]} (hX : P X) (hY : P Y)
      (hX₀ : Xᴴ * (1 : Matrix n n 𝔸ᶠ[E]) * X = 0) (hY₀ : Yᴴ * (1 : Matrix n n 𝔸ᶠ[E]) * Y = 0) :
      ∃ κ ∈ C, ((κ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * X = Y := by
    obtain ⟨X', M, hM, rfl⟩ := hX
    obtain ⟨Y', N, hN, rfl⟩ := hY
    rw [Matrix.mul_one, hgram] at hX₀ hY₀
    have hmap : (X'ᴴ * X').map Subtype.val = (Y'ᴴ * Y').map Subtype.val := hX₀.trans hY₀.symm
    obtain ⟨κ, hκ, hκX⟩ := exists_mem_integralAdelicUnitaryGroup_mul_eq h₄ h₇ hM hN
      (Matrix.map_injective Subtype.val_injective hmap)
    refine ⟨e.symm κ, ?_, ?_⟩
    · simpa only [C, Set.mem_ofPred_eq, MulEquiv.apply_symm_apply] using hκ
    · rwa [he']
  obtain ⟨κ, hκ, b, hb, h⟩ :=
    S.exists_mul_mul_k_eq_k_mul_of_witt (P := P) (C := C) (e.symm g) hB hWitt
  rw [Subgroup.coe_mul, he'] at h
  refine ⟨e κ, hκ, b, fun _ _ hij ↦ mem_blockTriangularGroup_iff.mp hb (hr _ _ hij), ?_⟩
  rwa [Subgroup.coe_mul, he]

/-- **The Iwasawa decomposition at the finite places, with the Levi decomposition.** Under the
hypotheses of `exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`, for a unit `j` of
`𝔸_f` with `star j = -j`, every `g ∈ G_f` has a right translate `g κ`, `κ ∈ K₀`, that is the
product `n(c, z) m(b, g₀)` of a unipotent element and the Levi element of some `b ∈ GL_p(𝔸_f)`
block upper triangular for `wt` and some `g₀` in the unitary group of the core. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq_unipotent_mul_levi {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (S : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) A₀ p) {j : 𝔸ᶠ[E]ˣ}
    (hj : star (j : 𝔸ᶠ[E]) = -j) (wt : p → α) (g : finiteAdelicUnitaryGroup E n) :
    ∃ κ ∈ integralAdelicUnitaryGroup E n,
      ∃ b : GL p 𝔸ᶠ[E], (b : Matrix p p 𝔸ᶠ[E]).BlockTriangular wt ∧
      ∃ (c : Matrix n₀ p 𝔸ᶠ[E]) (z : Matrix p p 𝔸ᶠ[E]) (g₀ : unitaryGroupOf A₀),
        ((g * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) =
          ((S.unipotent hj c z * S.levi (b, g₀) : unitaryGroupOf _) : GL n 𝔸ᶠ[E]) := by
  set e := MulEquiv.subgroupCongr (unitaryGroupOf_one (R := 𝔸ᶠ[E]) (n := n))
  have he' (x) : ((e.symm x : unitaryGroupOf (1 : Matrix n n 𝔸ᶠ[E])) : GL n 𝔸ᶠ[E]) = x :=
    MulEquiv.subgroupCongr_symm_apply _ x
  obtain ⟨κ, hκ, b, hb, h⟩ := S.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul h₄ h₇ wt g
  obtain ⟨c, z, ⟨b', g₀⟩, hx, hb', -⟩ := S.exists_eq_unipotent_mul_levi hj (e.symm (g * κ))
    (by rwa [he'])
  obtain rfl : b' = b := Units.ext hb'
  refine ⟨κ, hκ, b', hb, c, z, g₀, ?_⟩
  rw [← he' (g * κ), hx]

section Flag

variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {V₁ : FramedHermitianSpace E s₁}
  {V₂ : FramedHermitianSpace E s₂}

/-- **The Iwasawa decomposition along the flag `k_A ⊂ (k_A, k)`.** Let `E` contain primitive fourth
and seventh roots of unity, `D` a rational isotropic splitting, and let the frame of a splitting
`C` of the same space be `(k_A, k)` for a splitting `A` along one column. Every `G ∈ G_f` has a
right translate `G κ`, `κ ∈ K₀`, that acts on the finite adelic frame `(k_A, k)` of `C` by a block
upper triangular `b ∈ GL(𝔸_f)` whose lower diagonal block is invertible; so `G κ` acts on `k_A`
by the block `b₁₁` and sends `k` to `k_A b₁₂ + k b₂₂`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul_toBlocks {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {D : IsotropicSplitting V.gram V₀.gram p} {A : IsotropicSplitting V.gram V₁.gram Unit}
    {C : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)} (hC : C.k = fromCols A.k D.k)
    (G : finiteAdelicUnitaryGroup E n) :
    ∃ κ ∈ integralAdelicUnitaryGroup E n, ∃ b : GL (Unit ⊕ p) 𝔸ᶠ[E],
      (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₂₁ = 0 ∧
      IsUnit (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₂₂.det ∧
      (((G * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        C.finiteSplitting.k = C.finiteSplitting.k * (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]) ∧
      (((G * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        A.finiteSplitting.k =
          A.finiteSplitting.k * (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₁₁ ∧
      (((G * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        D.finiteSplitting.k =
          A.finiteSplitting.k * (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₁₂ +
            D.finiteSplitting.k * (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₂₂ := by
  -- rank the line `k_A` below the frame `k`
  obtain ⟨κ, hκ, b, hb, hbk⟩ :=
    exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul h₄ h₇ C.finiteSplitting
      (Sum.elim (fun _ ↦ (0 : ℕ)) fun _ ↦ 1) G
  set B := (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E])
  have hB₂₁ : B.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ by
    simpa [toBlocks₂₁] using hb (i := .inr i) (j := .inl j) (by simp)
  have hdet : IsUnit B.toBlocks₂₂.det := by
    have h : IsUnit B := b.isUnit
    rw [← fromBlocks_toBlocks B, hB₂₁] at h
    exact (isUnit_iff_isUnit_det _).1 (isUnit_fromBlocks_zero₂₁.1 h).2
  have hbk' := hbk
  rw [← fromBlocks_toBlocks B, hB₂₁, D.finiteSplitting_k_eq_fromCols hC, mul_fromCols,
    fromCols_mul_fromBlocks, fromCols_ext_iff, Matrix.mul_zero, add_zero] at hbk'
  exact ⟨κ, hκ, b, hB₂₁, hdet, hbk, hbk'⟩

end Flag

/-! ### The action of integral matrices on an integral frame -/

/-- **Integral matrices act on an integral frame by integral matrices.** Let `S` be an isotropic
splitting of `1_n` over `𝔸_f` whose frames `k` and `l` are integral, and let an integral matrix `M`
act on `k` by a matrix `a`, that is `M k = k a`. Then the entries of `a` are integral. -/
theorem mem_integralAdeles_of_mul_k_eq_k_mul (S : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) A₀ p)
    (hk : ∀ i j, S.k i j ∈ integralAdeles (𝓞 E) E) (hl : ∀ i j, S.l i j ∈ integralAdeles (𝓞 E) E)
    {M : Matrix n n 𝔸ᶠ[E]} (hM : ∀ i j, M i j ∈ integralAdeles (𝓞 E) E) {a : Matrix p p 𝔸ᶠ[E]}
    (ha : M * S.k = S.k * a) (i j : p) : a i j ∈ integralAdeles (𝓞 E) E := by
  -- `a = kCoord (M k)`, and `kCoord = lᴴ` since `S` splits `1_n`.
  rw [← S.kCoord_mul_k_mul a, ← ha, kCoord_def, Matrix.mul_one]
  exact mul_apply_mem (conjTranspose_apply_mem_integralAdeles hl) (mul_apply_mem hM hk) i j

/-- **`GL_n(Ô)` acts on an integral frame by elements of `GL_p(Ô)`.** Let `S` be an isotropic
splitting of `1_n` over `𝔸_f` whose frames `k` and `l` are integral, and let `κ ∈ GL_n(Ô)` act on
`k` by `a ∈ GL_p(𝔸_f)`, that is `κ k = k a`. Then `a ∈ GL_p(Ô)`. This applies to the elements of
`K₀` (`TauCeti.mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL`). -/
theorem mem_range_integralGL_of_mul_k_eq_k_mul
    (S : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) A₀ p)
    (hk : ∀ i j, S.k i j ∈ integralAdeles (𝓞 E) E) (hl : ∀ i j, S.l i j ∈ integralAdeles (𝓞 E) E)
    {κ : GL n 𝔸ᶠ[E]} (hκ : κ ∈ (integralGL E n (R := 𝓞 E)).range) {a : GL p 𝔸ᶠ[E]}
    (ha : (κ : Matrix n n 𝔸ᶠ[E]) * S.k = S.k * (a : Matrix p p 𝔸ᶠ[E])) :
    a ∈ (integralGL E p (R := 𝓞 E)).range := by
  obtain ⟨hκ_int, hκ_inv⟩ := mem_range_integralGL_iff.1 hκ
  -- `κ⁻¹` acts on `k` by `a⁻¹`.
  have ha_inv := S.inv_mul_k_of_mul_k ha
  exact mem_range_integralGL_iff.2 ⟨S.mem_integralAdeles_of_mul_k_eq_k_mul hk hl hκ_int ha,
    S.mem_integralAdeles_of_mul_k_eq_k_mul hk hl hκ_inv ha_inv⟩

/-- Let `S` split `1_n` over `𝔸_f` with integral frames `k` and `l`, let `G ∈ G_f` act on `k` by
`M`, and let `G κ`, for `κ ∈ K₀`, act on `k` by `b ∈ GL_p(𝔸_f)`. Then `b⁻¹ M` is integral: it is
the action of `κ⁻¹ ∈ K₀` on `k`. -/
theorem inv_mul_mem_integralAdeles_of_mul_k (S : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) A₀ p)
    (hk : ∀ i j, S.k i j ∈ integralAdeles (𝓞 E) E) (hl : ∀ i j, S.l i j ∈ integralAdeles (𝓞 E) E)
    {G κ : finiteAdelicUnitaryGroup E n} (hκ : κ ∈ integralAdelicUnitaryGroup E n)
    {M : Matrix p p 𝔸ᶠ[E]} {b : GL p 𝔸ᶠ[E]}
    (hG : ((G : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * S.k = S.k * M)
    (hb : (((G * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * S.k =
      S.k * (b : Matrix p p 𝔸ᶠ[E])) (i j : p) :
    (((b⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) * M) i j ∈ integralAdeles (𝓞 E) E := by
  -- `(G κ)⁻¹` acts on `k` by `b⁻¹`
  have hinv : ((((G * κ)⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      S.k = S.k * ((b⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) := by
    rw [Subgroup.coe_inv]
    exact S.inv_mul_k_of_mul_k hb
  have hκ' : (((κ⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * S.k =
      S.k * (((b⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) * M) := by
    rw [show κ⁻¹ = (G * κ)⁻¹ * G by group, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hG,
      ← Matrix.mul_assoc, hinv, Matrix.mul_assoc]
  exact S.mem_integralAdeles_of_mul_k_eq_k_mul hk hl
    (mem_integralAdelicUnitaryGroup_iff.1 (inv_mem hκ)) hκ' i j

end TauCeti.IsotropicSplitting
