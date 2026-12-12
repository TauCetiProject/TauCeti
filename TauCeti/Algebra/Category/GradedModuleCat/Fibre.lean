/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars
public import TauCeti.RingTheory.GradedAlgebra.Trivial
import TauCeti.Algebra.Category.GradedModuleCat.Reduction
import TauCeti.Algebra.Category.GradedModuleCat.Projective
import TauCeti.Algebra.Module.GradedModule.HomogeneousPart

/-!
# Extending a projective graded module from its fibre

For a nonnegatively graded augmented algebra `A` whose augmentation removes the positive-degree
part, a bounded-below projective graded module `M` is extended from its fibre `Q`, provided that
fibre is projective over the coefficient ring `k`. A homogeneous section of the fibre map
induces the isomorphism `A ⊗[k] Q ≃ M` by scalar extension.

The fibre `Q` is graded over the trivially graded `k`, and `A ⊗[k] Q` carries the total-degree
grading of `TauCeti.GradedModuleCat.extendScalars`. The comparison is the morphism that the
extension-restriction adjunction attaches to the section. Its isomorphism property comes from the
criterion of `GradedModuleCat.Reduction`, and the homogeneous section is chosen with
`InternalGrading.homogeneousPart`. All coefficient rings are commutative; neither freeness nor a
field hypothesis is required.

## Main definitions

* `TauCeti.GradedModuleCat.ofInternalGrading`: a graded `k`-module, as an object of the category
  of graded modules over the trivially graded `k`.

## Main results

* `TauCeti.GradedModuleCat.bijective_liftBaseChange_of_fiber`: a homogeneous section of the
  fibre map of a bounded-below projective graded module extends to a bijection
  `A ⊗[k] Q → M`.
* `TauCeti.GradedModuleCat.exists_tensorProduct_equiv_of_projective_fiber`: a bounded-below
  projective graded module is isomorphic, preserving degrees, to the scalar extension of its
  projective fibre, compatibly with the fibre map.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace TauCeti.GradedModuleCat

universe u

variable {k A M Q : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup Q] [Module k Q]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  (G : InternalGrading k M ℤ) (H : InternalGrading k Q ℤ)
  [SetLike.GradedSMul 𝒜 G.piece]

omit [GradedAlgebra 𝒜] in
/-- A fibre map whose kernel is the positive-degree action is compatible with the augmentation:
`q (a • x) = ε a • q x`. -/
private theorem fiber_map_smul (ε : A →ₐ[k] k) (q : M →ₗ[k] Q)
    (hqker : LinearMap.ker q = (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) (a : A) (x : M) :
    q (a • x) = ε a • q x := by
  have h : (a - algebraMap k A (ε a)) • x ∈ LinearMap.ker q :=
    hqker ▸ Submodule.smul_mem_smul (hε a) Submodule.mem_top
  rwa [LinearMap.mem_ker, sub_smul, map_sub, algebraMap_smul, q.map_smul, sub_eq_zero] at h

omit [GradedAlgebra 𝒜] in
/-- After removing its constant tensor, an element of the scalar extension belongs to the
positive-degree action. The constant tensor is computed through the fibre map. -/
private theorem sub_one_tmul_liftBaseChange_mem_positive
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q) (σ : Q →ₗ[k] M)
    (hqσ : q.comp σ = LinearMap.id)
    (hqa : ∀ a x, q (a • x) = ε a • q x)
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
    (z : A ⊗[k] Q) :
    z - 1 ⊗ₜ[k] q (σ.liftBaseChange A z) ∈
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k (A ⊗[k] Q)) := by
  have hqs (x : Q) : q (σ x) = x := LinearMap.congr_fun hqσ x
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.liftBaseChange_tmul, hqa, hqs, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, ← TensorProduct.sub_tmul]
    have hm := Submodule.smul_mem_smul (hε a)
      (Submodule.mem_top (x := (1 : A) ⊗ₜ[k] x))
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hm
  | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add, add_sub_add_comm] using
      Submodule.add_mem _ hx hy

/-- A `k`-module `Q` with an integer grading `H`, as a graded module over the trivially graded
ring `k`. Extending its scalars to `A` gives `A ⊗[k] Q` with the total-degree grading. -/
abbrev ofInternalGrading : GradedModuleCat.{u} (trivialGrading k k) :=
  { carrier := Q, grading := H }

/-- The degree-zero comparison `A ⊗[k] Q ⟶ M` attached by the extension-restriction adjunction
to a homogeneous section `σ` of the fibre map. -/
private abbrev fiberComparison (σ : Q →ₗ[k] M)
    (hσ : LinearMap.IsHomogeneous σ H.piece G.piece 0) :
    (extendScalars (algebraMap_mem_of_mem_trivialGrading 𝒜)).obj (ofInternalGrading H) ⟶
      ({ carrier := M, grading := G } : GradedModuleCat.{u} 𝒜) :=
  letI N := restrictScalarsObj (IsScalarTower.toAlgHom k k A)
    (algebraMap_mem_of_mem_trivialGrading 𝒜) { carrier := M, grading := G }
  -- The restricted module `N` has carrier `M`, and its `k`-action through `algebraMap k A` must
  -- not be synthesized as the `k`-action of `M`; hence the explicit instance arguments.
  ((extendRestrictScalarsAdj.{u} (algebraMap_mem_of_mem_trivialGrading 𝒜)).homEquiv _ _).symm
    (ofHom (N := N)
      (@LinearMap.mk k k _ _ (RingHom.id k) Q N _ _ _ N.isModule ⟨fun x => σ x, σ.map_add⟩
        fun c x => (σ.map_smul c x).trans (algebraMap_smul A c (σ x)).symm)
      (by
        have h (p : ℤ) (x : Q) (hx : x ∈ H.piece p) : σ x ∈ G.piece (p + 0) := hσ.map_mem hx
        let : Module k N := N.isModule
        exact LinearMap.isHomogeneous_def.mpr h))

private theorem fiberComparison_hom (σ : Q →ₗ[k] M)
    (hσ : LinearMap.IsHomogeneous σ H.piece G.piece 0) :
    (fiberComparison 𝒜 G H σ hσ).hom = σ.liftBaseChange A := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul a x => exact extendRestrictScalarsAdj_homEquiv_symm_apply_hom_tmul _ _ a x
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A homogeneous section of the fibre map of a bounded-below projective graded module over a
nonnegatively graded algebra extends to a bijection `A ⊗[k] Q → M`. The augmentation `ε`
removes precisely the positive-degree scalar part, and the fibre map `q` has kernel `A₊ M`. -/
theorem bijective_liftBaseChange_of_fiber [Module.Projective A M]
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q) (σ : Q →ₗ[k] M)
    (hσ : LinearMap.IsHomogeneous σ H.piece G.piece 0)
    (hqσ : q.comp σ = LinearMap.id)
    (hqker : LinearMap.ker q =
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
    (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) (bM : ℤ) (hM : ∀ p < bM, G.piece p = ⊥) :
    Function.Bijective (σ.liftBaseChange A) := by
  have hqs (x : Q) : q (σ x) = x := LinearMap.congr_fun hqσ x
  have hqa := fiber_map_smul 𝒜 ε q hqker hε
  let f := fiberComparison 𝒜 G H σ hσ
  have hX : ∀ p < bM, ((extendScalars (algebraMap_mem_of_mem_trivialGrading 𝒜)).obj
      (ofInternalGrading H)).grading.piece p = ⊥ := by
    refine fun d hd => bot_unique
      (extendScalarsObj_piece_le_of_add_eq (algebraMap_mem_of_mem_trivialGrading 𝒜) _ ?_)
    intro p r hpr a ha x hx
    by_cases hp : p < 0
    · have ha0 : a = 0 := by simpa [h𝒜 p hp] using ha
      simp [ha0]
    · have hσx : σ x ∈ G.piece (r + 0) := hσ.map_mem hx
      rw [hM (r + 0) (by omega), Submodule.mem_bot] at hσx
      have hx0 : x = 0 := by rw [← hqs x, hσx, map_zero]
      simp [hx0]
  have hf : Function.Bijective (positiveReduction f) := by
    have hfh : f.hom = σ.liftBaseChange A := fiberComparison_hom 𝒜 G H σ hσ
    constructor
    · refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun z hz => ?_)
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      have hz' : σ.liftBaseChange A z ∈ LinearMap.ker q := by
        rw [hqker]
        rw [LinearMap.mem_ker, Submodule.mkQ_apply, positiveReduction_mk, hfh] at hz
        exact (Submodule.Quotient.mk_eq_zero _).mp hz
      have hz0 : q (σ.liftBaseChange A z) = 0 := LinearMap.mem_ker.mp hz'
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      simpa only [hz0, TensorProduct.tmul_zero, sub_zero] using
        sub_one_tmul_liftBaseChange_mem_positive 𝒜 ε q σ hqσ hqa hε z
    · intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      refine ⟨Submodule.Quotient.mk ((1 : A) ⊗ₜ[k] q y), ?_⟩
      rw [positiveReduction_mk]
      apply (Submodule.Quotient.eq _).mpr
      rw [← hqker]
      simp only [LinearMap.mem_ker, map_sub]
      rw [hfh, LinearMap.liftBaseChange_tmul, one_smul, hqs, sub_self]
  have : IsIso f := isIso_of_bijective_positiveReduction hX hM f hf
  rw [← fiberComparison_hom 𝒜 G H σ hσ]
  exact (isIso_iff_bijective f).mp inferInstance

/-- A bounded-below projective graded module over a nonnegatively graded algebra is a scalar
extension of its fibre. The equivalence preserves total degree and induces the identity on the
fibre. The fibre is specified by a surjective homogeneous map with kernel the positive-degree
action. Projectivity of the fibre over `k` is assumed, rather than derived from that of `M`,
because deriving it needs the identification of the fibre with the base change of `M` along
the augmentation, which this file does not provide. -/
theorem exists_tensorProduct_equiv_of_projective_fiber
    [Module.Projective A M] [Module.Projective k Q]
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q)
    (hq : LinearMap.IsHomogeneous q G.piece H.piece 0)
    (hsurj : Function.Surjective q)
    (hqker : LinearMap.ker q =
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
    (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) (bM : ℤ) (hM : ∀ p < bM, G.piece p = ⊥) :
    ∃ e : A ⊗[k] Q ≃ₗ[A] M,
      LinearMap.IsHomogeneous e.toLinearMap
        (extendScalarsObj (algebraMap_mem_of_mem_trivialGrading 𝒜)
          (ofInternalGrading H)).grading.piece G.piece 0 ∧
      ∀ x, q (e (1 ⊗ₜ[k] x)) = x := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let σ := H.homogeneousPart G s 0
  have hσ : LinearMap.IsHomogeneous σ H.piece G.piece 0 :=
    H.isHomogeneous_homogeneousPart G s 0
  have hqσ : q.comp σ = LinearMap.id := by
    rw [H.comp_homogeneousPart G H s 0 hq, hs]
    exact H.homogeneousPart_eq_self H LinearMap.id 0 (LinearMap.isHomogeneous_id H.piece)
  let e := LinearEquiv.ofBijective (σ.liftBaseChange A)
    (bijective_liftBaseChange_of_fiber 𝒜 G H ε q σ hσ hqσ hqker hε h𝒜 bM hM)
  refine ⟨e, ?_, fun x => ?_⟩
  · have h := (fiberComparison 𝒜 G H σ hσ).isHomogeneous
    rwa [fiberComparison_hom] at h
  · simpa only [e, LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul, one_smul,
      LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hqσ x

end TauCeti.GradedModuleCat
