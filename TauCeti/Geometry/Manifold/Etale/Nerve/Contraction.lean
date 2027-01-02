/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.DeRham.Simplicial
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.FiberSum
public import TauCeti.Geometry.Manifold.Etale.Nerve.Simplicial
public import TauCeti.Topology.CategoryTheory.Cutoff
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.CategoryTheory.ComposableArrows.FiberSum
import TauCeti.CategoryTheory.Category.QuiverTotal
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Diffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The cutoff contraction of differential forms on the nerve of a proper étale groupoid

Let `C` be an étale Lie groupoid with nerve `N` (`TauCeti.etaleNerve`), and let `c` be a smooth
cutoff function on its objects (`TauCeti.Quiver.IsCutoff`). Prepending an arrow weighted by `c`
defines operators

`h : Ω^q(N_{p+1}) → Ω^q(N_p)`, `(h φ)_σ = ∑_{b : y → x₀} c(y) φ_{(b, σ)}`, `σ = (x₀ → ⋯ → x_p)`,

where tangent vectors at `σ` and at the string `(b, σ)` are identified by the derivative of the face
deleting the first vertex, a local diffeomorphism. In other words, `h φ` is the sum of the form
`(c ∘ left) φ` over the fibres of this face (`TauCeti.etaleNerve.cutoffPrepend`). With
`D = ∑ᵢ (-1)ⁱ δᵢ^*` the alternating sum of the face pullbacks,

$$h \circ D + D \circ h = 1$$

on forms on strings of at least one arrow (`TauCeti.etaleNerve.cutoffPrepend_faceSum_add`), because
`h ∘ δ₀^* = 1` by the projection formula for fibre sums and `h ∘ δ_{j+1}^* = δ_j^* ∘ h` by base
change. So a form `φ` of positive simplicial degree with `D φ = 0` has the explicit primitive `h φ`
(`TauCeti.etaleNerve.faceSum_cutoffPrepend_of_faceSum_eq_zero`).

In simplicial degree zero no cutoff is needed: under the diffeomorphism of `N_0` with the objects,
the forms with `D φ = 0` are the invariant forms `s^* η = t^* η`
(`TauCeti.etaleNerve.faceSum_zero_eq_zero_iff`).

This is the version for differential forms of the contraction of cochains
`TauCeti.nerveCochainComplex.cutoffHomotopy`.

## References

* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2.
-/

public noncomputable section

open CategoryTheory Opposite Set Simplicial Topology
open scoped Manifold ContDiff

universe v u

namespace TauCeti.etaleNerve

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {C : Type u} [Category.{v} C] [IsGroupoid C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsTopologicalGroupoid C] [IsManifold I ∞ C]
  (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  (ht : IsLocalDiffeomorph J I ∞ (Quiver.Total.right : Quiver.Total C → C))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
  {c : C^∞⟮I, C; ℝ⟯} (hc : Quiver.IsCutoff c)

/-! ### Invariant forms as the kernel in degree zero -/

section DegreeZero

/-- The manifold of strings of no arrows is diffeomorphic to the manifold of objects, by taking the
only vertex. -/
def zeroDiffeomorph : (etaleNerve I C hs ht) _⦋0⦌ ≃ₘ⟮I, I⟯ C where
  toFun σ := (σ : ComposableArrows C 0).left
  invFun := ComposableArrows.mk₀
  left_inv _ := ComposableArrows.ext₀ rfl
  right_inv _ := rfl
  contMDiff_toFun := (isLocalDiffeomorph_obj I hs ht (op ⦋0⦌) 0).contMDiff
  contMDiff_invFun := by
    let e := ComposableArrows.zeroHomeomorph hs.contMDiff.continuous
      IsTopologicalGroupoid.continuous_unit
    have he : (e.symm : C → ComposableArrows C 0) = ComposableArrows.mk₀ :=
      funext (ComposableArrows.zeroHomeomorph_symm_apply hs.contMDiff.continuous
        IsTopologicalGroupoid.continuous_unit)
    have hcont : Continuous (ComposableArrows.mk₀ : C → ComposableArrows C 0) :=
      he ▸ e.continuous_symm
    -- Taking the vertex is a local diffeomorphism with section `mk₀`.
    exact fun x ↦ (IsLocalDiffeomorphAt.of_comp_left
      (M := C) (N := (etaleNerve I C hs ht) _⦋0⦌) (e := ComposableArrows.mk₀)
      ((Diffeomorph.refl I C ∞).isLocalDiffeomorph x)
      (isLocalDiffeomorph_obj I hs ht (op ⦋0⦌) 0 (ComposableArrows.mk₀ x))
      hcont.continuousAt).contMDiffAt

/-- The diffeomorphism from strings of no arrows to the objects takes the only vertex. -/
@[simp]
theorem zeroDiffeomorph_apply (σ : ComposableArrows C 0) : zeroDiffeomorph hs ht σ = σ.left :=
  (rfl)

variable [IsManifold J ∞ (Quiver.Total C)]

/-- On forms pulled back from the objects, the alternating face sum in degree zero is the
difference of the target and source pullbacks. -/
theorem faceSum_zero_mpullback_zeroDiffeomorph (η : SmoothForm I C F q) :
    SmoothForm.faceSum (etaleNerve I C hs ht) 0
        (SmoothForm.mpullback (zeroDiffeomorph hs ht) (zeroDiffeomorph hs ht).contMDiff η) =
      SmoothForm.mpullback _
        (isLocalDiffeomorph_totalArrow I hs ht (op ⦋1⦌) 0 1 (Fin.zero_le _)).contMDiff
        (SmoothForm.mpullback _ ht.contMDiff η - SmoothForm.mpullback _ hs.contMDiff η) := by
  rw [SmoothForm.faceSum_apply, Fin.sum_univ_two, map_sub]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
  have ha := (isLocalDiffeomorph_totalArrow I hs ht (op ⦋1⦌) 0 1 (Fin.zero_le _)).contMDiff
  congr 1
  · exact SmoothForm.mpullback_mpullback_of_comp_eq ((etaleNerve I C hs ht).δ 0).hom.contMDiff
      (zeroDiffeomorph hs ht).contMDiff ha ht.contMDiff
      (funext fun σ ↦ (ComposableArrows.totalArrow_right σ 0 1 (Fin.zero_le _)).symm) η
  · exact SmoothForm.mpullback_mpullback_of_comp_eq ((etaleNerve I C hs ht).δ 1).hom.contMDiff
      (zeroDiffeomorph hs ht).contMDiff ha hs.contMDiff
      (funext fun σ ↦ (ComposableArrows.totalArrow_left σ 0 1 (Fin.zero_le _)).symm) η

/-- **Invariant forms are the cocycles of simplicial degree zero.** The alternating face sum of a
form on strings of no arrows vanishes exactly when the form is the pullback of an invariant form on
the objects. -/
theorem faceSum_zero_eq_zero_iff {φ : SmoothForm I ((etaleNerve I C hs ht) _⦋0⦌) F q} :
    SmoothForm.faceSum (etaleNerve I C hs ht) 0 φ = 0 ↔
      ∃ η ∈ Quiver.invariantForms I J hs.contMDiff ht.contMDiff F q,
        SmoothForm.mpullback (zeroDiffeomorph hs ht) (zeroDiffeomorph hs ht).contMDiff η = φ := by
  let e := zeroDiffeomorph hs ht
  obtain ⟨η, rfl⟩ : ∃ η, SmoothForm.mpullback e e.contMDiff η = φ :=
    ⟨_, SmoothForm.mpullback_mpullback_symm e φ⟩
  have ha := isLocalDiffeomorph_totalArrow I hs ht (op ⦋1⦌) 0 1 (Fin.zero_le _)
  -- Every arrow is a string of one arrow, so pullback to strings of one arrow is injective.
  have hsurj : Function.Surjective fun σ : ComposableArrows C 1 ↦
      σ.totalArrow 0 1 (Fin.zero_le _) := fun a ↦
    ⟨.mk₁ a.hom, (ComposableArrows.totalArrow_def _ 0 1 (Fin.zero_le _)).trans rfl⟩
  have hinj : Function.Injective (SmoothForm.mpullback (F := F) (k := q) _ ha.contMDiff) :=
    fun α β h ↦ Subtype.ext (ha.mpullback_injective (by simp) hsurj
      (by simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val h))
  rw [faceSum_zero_mpullback_zeroDiffeomorph, map_eq_zero_iff _ hinj, sub_eq_zero, eq_comm,
    ← Quiver.mem_invariantForms_iff]
  refine ⟨fun h ↦ ⟨η, h, rfl⟩, ?_⟩
  rintro ⟨η', h, hη⟩
  exact Function.LeftInverse.injective (SmoothForm.mpullback_symm_mpullback e) hη ▸ h

end DegreeZero

/-! ### Prepending arrows weighted by a cutoff function -/

/-- The cutoff function at the first vertex, as a smooth function on a level of the nerve. -/
private def weight (c : C^∞⟮I, C; ℝ⟯) (p : ℕ) : C^∞⟮I, (etaleNerve I C hs ht) _⦋p⦌; ℝ⟯ :=
  ⟨fun σ ↦ c (σ : ComposableArrows C p).left,
    c.contMDiff.comp (isLocalDiffeomorph_obj I hs ht (op ⦋p⦌) 0).contMDiff⟩

include hc in
/-- The weight sums to one over the fibres of the face deleting the first vertex. -/
private theorem finsum_weight (p : ℕ) (σ : (etaleNerve I C hs ht) _⦋p⦌) :
    ∑ᶠ τ ∈ (etaleNerve I C hs ht).δ (0 : Fin (p + 2)) ⁻¹' {σ}, weight hs ht c (p + 1) τ = 1 := by
  refine (ComposableArrows.finsum_mem_preimage_δ₀_singleton
    (fun τ : ComposableArrows C (p + 1) ↦ c τ.left) σ).trans ?_
  refine Eq.trans ?_ (hc.finsum_eq_one (ComposableArrows.left σ))
  exact Quiver.Total.finsum_costar_eq_finsum_mem_preimage_left_singleton _ _

variable [T2Space (Quiver.Total C)]

include hc in
/-- The support of the weight is proper over the face deleting the first vertex. -/
private theorem isCompact_preimage_inter_tsupport_weight (p : ℕ)
    ⦃K : Set ((etaleNerve I C hs ht) _⦋p⦌)⦄ (hK : IsCompact K) :
    IsCompact ((etaleNerve I C hs ht).δ (0 : Fin (p + 2)) ⁻¹' K ∩
      tsupport (weight hs ht c (p + 1))) := by
  have : T2Space C := (IsTopologicalGroupoid.isEmbedding_unit C).t2Space
  have hcomp := IsTopologicalGroupoid.continuous_comp (C := C)
  simp only [Quiver.Total.comp_def] at hcomp
  have hcinv ⦃K : Set C⦄ (hK : IsCompact K) :
      IsCompact (Quiver.Total.right ⁻¹' K ∩ Quiver.Total.left ⁻¹' tsupport c) :=
    IsTopologicalGroupoid.isCompact_preimage_right_inter_preimage_left_iff.2
      (hc.isCompact_preimage_inter hK)
  have hleft : Continuous fun τ : ComposableArrows C (p + 1) ↦ τ.left :=
    ComposableArrows.continuous_obj hs.contMDiff.continuous 0
  refine (ComposableArrows.isCompact_preimage_δ₀_inter hs.contMDiff.continuous
    IsTopologicalGroupoid.continuous_unit hcomp ht.contMDiff.continuous hcinv hK).of_isClosed_subset
      ((hK.isClosed.preimage ((etaleNerve I C hs ht).δ 0).hom.contMDiff.continuous).inter
        (isClosed_tsupport _))
      (inter_subset_inter_right _ (tsupport_comp_subset_preimage c hleft))

variable [FiniteDimensional ℝ E]

/-- **Prepending an arrow weighted by a cutoff function**, as an operator on forms on the nerve. The
value of the image of `φ` at a string `σ` is the sum, over the arrows `b : y ⟶ x₀` into the first
vertex of `σ`, of `c y` times the value of `φ` at the string with `b` prepended. -/
def cutoffPrepend (p : ℕ) :
    SmoothForm I ((etaleNerve I C hs ht) _⦋p + 1⦌) F q →ₗ[ℝ]
      SmoothForm I ((etaleNerve I C hs ht) _⦋p⦌) F q :=
  haveI : LocallyCompactSpace ((etaleNerve I C hs ht) _⦋p⦌) :=
    Manifold.locallyCompact_of_finiteDimensional I
  SmoothForm.fiberSum _ (isLocalDiffeomorph_map I hs ht (SimplexCategory.δ (0 : Fin (p + 2))).op)
    (weight hs ht c (p + 1)) (isCompact_preimage_inter_tsupport_weight hs ht hc p)

/-- The value of `cutoffPrepend` at a string `σ` and tangent vectors `v i` at `σ`, as a sum over the
strings `τ` from which deleting the first vertex gives `σ`. The vectors are carried to `τ` by the
inverse of the derivative of the face deleting the first vertex. -/
theorem cutoffPrepend_apply (p : ℕ) (φ : SmoothForm I ((etaleNerve I C hs ht) _⦋p + 1⦌) F q)
    (σ : (etaleNerve I C hs ht) _⦋p⦌) (v : Fin q → TangentSpace I σ) :
    (cutoffPrepend hs ht hc p φ).val σ v =
      ∑ᶠ τ ∈ (etaleNerve I C hs ht).δ (0 : Fin (p + 2)) ⁻¹' {σ}, c (ComposableArrows.left τ) •
        φ.val τ fun i ↦
          (mfderiv I I ((etaleNerve I C hs ht).δ (0 : Fin (p + 2))) τ).inverse (v i) :=
  haveI : LocallyCompactSpace ((etaleNerve I C hs ht) _⦋p⦌) :=
    Manifold.locallyCompact_of_finiteDimensional I
  SmoothForm.fiberSum_apply φ σ v

/-- Prepending arrows is a left inverse of pulling back along the face deleting the first vertex. -/
theorem cutoffPrepend_mpullback_δ_zero (p : ℕ)
    (φ : SmoothForm I ((etaleNerve I C hs ht) _⦋p⦌) F q) :
    cutoffPrepend hs ht hc p (SmoothForm.mpullback ((etaleNerve I C hs ht).δ (0 : Fin (p + 2)))
      ((etaleNerve I C hs ht).δ 0).hom.contMDiff φ) = φ :=
  haveI : LocallyCompactSpace ((etaleNerve I C hs ht) _⦋p⦌) :=
    Manifold.locallyCompact_of_finiteDimensional I
  SmoothForm.fiberSum_mpullback (finsum_weight hs ht hc p) φ

/-- Prepending arrows commutes with pulling back along the faces deleting a later vertex. -/
theorem cutoffPrepend_mpullback_δ_succ (p : ℕ) (j : Fin (p + 2))
    (φ : SmoothForm I ((etaleNerve I C hs ht) _⦋p + 1⦌) F q) :
    cutoffPrepend hs ht hc (p + 1) (SmoothForm.mpullback ((etaleNerve I C hs ht).δ j.succ)
      ((etaleNerve I C hs ht).δ j.succ).hom.contMDiff φ) =
    SmoothForm.mpullback ((etaleNerve I C hs ht).δ j) ((etaleNerve I C hs ht).δ j).hom.contMDiff
      (cutoffPrepend hs ht hc p φ) := by
  have (n : ℕ) : LocallyCompactSpace ((etaleNerve I C hs ht) _⦋n⦌) :=
    Manifold.locallyCompact_of_finiteDimensional I
  refine (SmoothForm.mpullback_fiberSum (hw' := isCompact_preimage_inter_tsupport_weight hs ht hc _)
    _ _ ?_ ?_ ?_ φ).symm
  · funext τ
    exact (nerve C).δ_comp_δ_apply (Fin.zero_le j) τ
  · exact fun σ ↦ nerve.bijOn_δ_succ j σ
  · -- Deleting a vertex other than the first one does not change the first vertex.
    exact fun τ ↦ congrArg (fun i ↦ c ((τ : ComposableArrows C (p + 2)).obj i))
      (Fin.succ_succAbove_zero j).symm

/-- **The contraction in positive simplicial degree.** For a form `φ` on strings of at least one
arrow, prepending to the alternating face sum of `φ` plus the alternating face sum of the prepended
form is `φ`. -/
theorem cutoffPrepend_faceSum_add (p : ℕ)
    (φ : SmoothForm I ((etaleNerve I C hs ht) _⦋p + 1⦌) F q) :
    cutoffPrepend hs ht hc (p + 1) (SmoothForm.faceSum (etaleNerve I C hs ht) (p + 1) φ) +
      SmoothForm.faceSum (etaleNerve I C hs ht) p (cutoffPrepend hs ht hc p φ) = φ := by
  have h (j : Fin (p + 2)) : cutoffPrepend hs ht hc (p + 1) ((-1 : ℤ) ^ (j.succ : ℕ) •
      SmoothForm.mpullback ((etaleNerve I C hs ht).δ j.succ)
        ((etaleNerve I C hs ht).δ j.succ).hom.contMDiff φ) =
      -((-1 : ℤ) ^ (j : ℕ) • SmoothForm.mpullback ((etaleNerve I C hs ht).δ j)
        ((etaleNerve I C hs ht).δ j).hom.contMDiff (cutoffPrepend hs ht hc p φ)) := by
    rw [← cutoffPrepend_mpullback_δ_succ, Fin.val_succ, pow_succ, mul_neg_one, ← neg_smul]
    exact map_zsmul _ _ _
  rw [SmoothForm.faceSum_apply, SmoothForm.faceSum_apply, Fin.sum_univ_succ, map_add, map_sum,
    Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_neg_distrib, neg_add_cancel_right, Fin.val_zero,
    pow_zero, one_smul, cutoffPrepend_mpullback_δ_zero]

/-- **Explicit primitives.** A form on strings of at least one arrow whose alternating face sum
vanishes is the alternating face sum of the form obtained by prepending. -/
theorem faceSum_cutoffPrepend_of_faceSum_eq_zero {p : ℕ}
    {φ : SmoothForm I ((etaleNerve I C hs ht) _⦋p + 1⦌) F q}
    (hφ : SmoothForm.faceSum (etaleNerve I C hs ht) (p + 1) φ = 0) :
    SmoothForm.faceSum (etaleNerve I C hs ht) p (cutoffPrepend hs ht hc p φ) = φ := by
  simpa [hφ] using cutoffPrepend_faceSum_add hs ht hc p φ

end TauCeti.etaleNerve
