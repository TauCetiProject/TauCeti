/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Bessel.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Conjugation

/-!
# The anti-involution of `U(V)` preserving `U(W)`

Let `f` be a frame of a relevant pair `i : W → V` of hermitian spaces over a commutative ring
`K` with involution `σ`, so that `V = i W ⊕ (H^r ⊥ ⟨a⟩)`. For conjugations `c_W` and `c_V`
compatible with `i`, for instance a conjugation of `W` and its extension across the frame
(`TauCeti.SignedHermitianSpace.RelevantFrame.conjugation`), the anti-involutions
`ι (g) = c g⁻¹ c` of `U(W)` and `U(V)` correspond under the embedding of `U(W)` in `U(V)` that
fixes the complement (`TauCeti.SignedHermitianSpace.RelevantFrame.unitaryEmbedding`). Hence the
anti-involution of `U(V)` preserves the embedded `U(W)`
(`TauCeti.SignedHermitianSpace.RelevantFrame.unop_antiInvolution_mem_range_unitaryEmbedding_iff`).
In codimension one, for unitary groups over a non-archimedean local field of characteristic zero,
this is the anti-involution of the theorem of Aizenbud, Gourevitch, Rallis and Schiffmann (not
proved here): every distribution on `U(V)` invariant under conjugation by `U(W)` is invariant
under it.

## Main statements

* `TauCeti.SignedHermitianSpace.RelevantFrame.unitaryEmbedding_conjIsometry`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.unitaryEmbedding_unop_antiInvolution`: the
  embedding of `U(W)` intertwines the conjugations and the anti-involutions.
* `TauCeti.SignedHermitianSpace.RelevantFrame.unop_antiInvolution_mem_range_unitaryEmbedding_iff`:
  the anti-involution of `U(V)` preserves the embedded `U(W)`.

## References

* A. Aizenbud, D. Gourevitch, S. Rallis and G. Schiffmann, *Multiplicity one theorems*, Ann. of
  Math. 172 (2010), 1407–1434, Theorem 2′.
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §§12 and 14.
-/
public section

namespace TauCeti

namespace SignedHermitianSpace

variable {K W V : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ}

namespace RelevantFrame

variable (f : RelevantFrame HW HV i r)

/-! ### The anti-involution preserves the embedded `U(W)` -/

section AntiInvolution

variable [RingHomInvPair σ σ] {cW : Conjugation HW} {cV : Conjugation HV}

omit [RingHomInvPair σ σ] in
/-- A conjugation of `V` extending one of `W` along `i` preserves the orthogonal complement of
`i W`. -/
private theorem form_apply_conjugation_eq_zero (hc : ∀ w, cV (i w) = i (cW w)) {v : V}
    (hv : ∀ w, HV.form (i w) v = 0) (w : W) : HV.form (i w) (cV v) = 0 := by
  have h : cV (i (cW w)) = i w := by rw [hc, cW.apply_apply]
  rw [← h, cV.map_app, hv, map_zero]

/-- **The embedding of `U(W)` intertwines the conjugations.** For conjugations `c_W`, `c_V`
compatible with `i`, the embedding of `U(W)` sends the conjugate isometry `c_W g c_W` to
`c_V g c_V`. -/
theorem unitaryEmbedding_conjIsometry (hc : ∀ w, cV (i w) = i (cW w))
    (g : HW.form.isometryGroup) :
    f.unitaryEmbedding (cW.conjIsometry g) = cV.conjIsometry (f.unitaryEmbedding g) := by
  ext v
  obtain ⟨_, ⟨w, rfl⟩, _, ⟨p, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (f.sup_eq_top ▸ Submodule.mem_top (x := v))
  have hp (w : W) : HV.form (i w) (relevantComplementMap K f.x f.y f.e p) = 0 :=
    f.form_apply_relevantComplementMap w p
  simp only [map_add, Conjugation.conjIsometry_apply_apply, unitaryEmbedding_apply_apply, hc,
    f.unitaryEmbedding_apply_of_forall_form_eq_zero _ hp,
    f.unitaryEmbedding_apply_of_forall_form_eq_zero _
      (form_apply_conjugation_eq_zero hc hp), Conjugation.apply_apply]

/-- **The embedding of `U(W)` intertwines the anti-involutions.** For conjugations `c_W`, `c_V`
compatible with `i`, the anti-involution `ι (g) = c g⁻¹ c` of `U(V)` restricts on the embedded
`U(W)` to the anti-involution of `U(W)`. -/
theorem unitaryEmbedding_unop_antiInvolution (hc : ∀ w, cV (i w) = i (cW w))
    (g : HW.form.isometryGroup) :
    f.unitaryEmbedding (cW.antiInvolution g).unop =
      (cV.antiInvolution (f.unitaryEmbedding g)).unop := by
  rw [Conjugation.unop_antiInvolution, Conjugation.unop_antiInvolution, ← map_inv,
    f.unitaryEmbedding_conjIsometry hc]

/-- **The anti-involution of `U(V)` preserves the embedded `U(W)`.** For conjugations `c_W`,
`c_V` compatible with `i`, an isometry `g` of `V` lies in the image of `U(W)` exactly when
`c_V g⁻¹ c_V` does. -/
theorem unop_antiInvolution_mem_range_unitaryEmbedding_iff (hc : ∀ w, cV (i w) = i (cW w))
    {g : HV.form.isometryGroup} :
    (cV.antiInvolution g).unop ∈ f.unitaryEmbedding.range ↔ g ∈ f.unitaryEmbedding.range := by
  have key {g : HV.form.isometryGroup} (hg : g ∈ f.unitaryEmbedding.range) :
      (cV.antiInvolution g).unop ∈ f.unitaryEmbedding.range := by
    obtain ⟨g, rfl⟩ := hg
    exact ⟨_, f.unitaryEmbedding_unop_antiInvolution hc g⟩
  refine ⟨fun hg ↦ ?_, key⟩
  simpa using key hg

end AntiInvolution

end RelevantFrame

end SignedHermitianSpace

end TauCeti
