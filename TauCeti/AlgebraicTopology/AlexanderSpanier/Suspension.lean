/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Relative
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy

/-!
# The suspension isomorphism of a cylinder in Alexander–Spanier cohomology

Let `Y` be a topological space and `Λ` an algebra over a commutative ring `R`. The cylinder
`Y × I` over `Y`, with `I = [0, 1]`, has the two ends `Y × {0, 1} = Y × ∂I`. The **suspension
class** of the cylinder (`TauCeti.AlexanderSpanier.cylinderClass`) is

`u = δ e ∈ H¹(Y × I, Y × ∂I; Λ)`,

the image under the connecting morphism of the pair of the class `e ∈ H⁰(Y × ∂I; Λ)` of the
locally constant function equal to `1` on the top `Y × {1}` and to `0` on the bottom `Y × {0}`.

For compact `Y`, cup product with `u` of the pullback along the projection `p : Y × I → Y` is the
**suspension isomorphism**

`Hʲ(Y; Λ) ≅ H^{j+1}(Y × I, Y × ∂I; Λ)`, `v ↦ p^* v ⌣ u`,

in every degree `j` (`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_cylinderClass`,
packaged as `TauCeti.AlexanderSpanier.cylinderSuspensionEquiv`). The proof runs through the exact
sequence of the pair `(Y × I, Y × ∂I)`:

* by homotopy invariance every class of the compact cylinder is pulled back from `Y`, through the
  deformation of the cylinder onto its bottom;
* a class on the ends is determined by its restrictions to the two ends, which are clopen
  (`TauCeti.AlexanderSpanier.eq_zero_of_cohomologyMap_subtypeVal_eq_zero_of_isClopen`);
* the connecting morphism is linear over the cohomology of the cylinder up to sign
  (`TauCeti.AlexanderSpanier.connectingHom_cohomologyCup`), so `p^* v ⌣ u = ± δ(p^* v ⌣ e)`, where
  `p^* v ⌣ e` is `v` on the top and `0` on the bottom.

So the classes on the ends are the sums of a class restricted from the cylinder, killed by `δ`,
and a unique class `p^* v ⌣ e`; and the map to `H^{j+1}(Y × I; Λ)` vanishes, since the restriction
`H^{j+1}(Y × I; Λ) → H^{j+1}(Y × ∂I; Λ)` is injective.

This is the case `K = 1` of the shifted cup module of the pair `(Y × [0, 1]^K, Y × ∂[0, 1]^K)` in
the cup-length argument of Conley and Zehnder, for `Y` the circle of diagonal roots of a closing
block.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4 and 6.5.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval

universe w u v

namespace TauCeti.AlexanderSpanier

variable {R : Type w} [CommRing R] {Λ : Type v} [Ring Λ] [Algebra R Λ]

section Cylinder

variable {Y : Type u} [TopologicalSpace Y]

/-- The inclusion `y ↦ (y, t)` of `Y` onto an end `Y × {t}` of the cylinder, for `t ∈ {0, 1}`. -/
private def endIncl (t : I) (ht : t = 0 ∨ t = 1) :
    C(Y, (Set.univ ×ˢ {0, 1} : Set (Y × I))) :=
  ⟨fun y ↦ ⟨(y, t), by simpa using ht⟩, by fun_prop⟩

/-- The projection `Y × {0, 1} → Y`. -/
private def endsFst : C((Set.univ ×ˢ {0, 1} : Set (Y × I)), Y) :=
  ContinuousMap.fst.comp (ContinuousMap.subtypeVal _)

private lemma endsFst_comp_endIncl (t : I) (ht : t = 0 ∨ t = 1) :
    (endsFst (Y := Y)).comp (endIncl t ht) = ContinuousMap.id Y :=
  rfl

private lemma cohomologyMap_endIncl_endsFst (t : I) (ht : t = 0 ∨ t = 1) {n : ℕ}
    (v : cohomology R Y Λ n) :
    (cohomologyMap R Λ (endIncl t ht) n).hom ((cohomologyMap R Λ endsFst n).hom v) = v := by
  rw [← cohomologyMap_comp_apply, endsFst_comp_endIncl, cohomologyMap_id]
  rfl

/-- The top end `Y × {1}`, as a subset of the ends `Y × {0, 1}`. -/
private def top : Set (Set.univ ×ˢ {0, 1} : Set (Y × I)) :=
  {p | (p : Y × I).2 = 1}

private lemma isClopen_top : IsClopen (top (Y := Y)) := by
  constructor
  · exact isClosed_eq (by fun_prop) continuous_const
  · have : top (Y := Y) =
        ({p | (p : Y × I).2 ≠ 0} : Set (Set.univ ×ˢ {0, 1} : Set (Y × I))) := by
      ext p
      have := p.property.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h <;> simp [top, h]
    rw [this]
    exact isOpen_ne_fun (by fun_prop) continuous_const

variable (R Λ Y) in
/-- The class in `H⁰(Y × {0, 1}; Λ)` of the function which is `1` on `Y × {1}` and `0` on
`Y × {0}`. -/
private def endsClass : cohomology R (Set.univ ×ˢ {0, 1} : Set (Y × I)) Λ 0 :=
  (cohomologyZeroIso R _ Λ).inv.hom (LocallyConstant.charFn Λ isClopen_top)

private lemma cohomologyMap_endIncl_zero_endsClass :
    (cohomologyMap R Λ (endIncl (Y := Y) 0 (.inl rfl)) 0).hom (endsClass R Λ Y) = 0 := by
  have : (LocallyConstant.charFn Λ isClopen_top).comap (endIncl (Y := Y) 0 (.inl rfl)) = 0 := by
    ext y
    exact Set.indicator_of_notMem (by simp [endIncl, top]) _
  rw [endsClass, cohomologyMap_cohomologyZeroIso_inv_apply, this, map_zero]

private lemma cohomologyMap_endIncl_one_endsClass :
    (cohomologyMap R Λ (endIncl (Y := Y) 1 (.inr rfl)) 0).hom (endsClass R Λ Y) =
      cohomologyOne R Y Λ := by
  have : (LocallyConstant.charFn Λ isClopen_top).comap (endIncl (Y := Y) 1 (.inr rfl)) = 1 := by
    ext y
    exact Set.indicator_of_mem (by simp [endIncl, top]) _
  rw [endsClass, cohomologyMap_cohomologyZeroIso_inv_apply, this,
    ← cohomologyZeroIso_hom_cohomologyOne (R := R), Iso.hom_inv_id_apply]

/-- A class on the ends `Y × {0, 1}` vanishes as soon as it vanishes on both ends. -/
private lemma eq_zero_of_cohomologyMap_endIncl_eq_zero {n : ℕ}
    {c : cohomology R (Set.univ ×ˢ {0, 1} : Set (Y × I)) Λ n}
    (h₀ : (cohomologyMap R Λ (endIncl 0 (.inl rfl)) n).hom c = 0)
    (h₁ : (cohomologyMap R Λ (endIncl 1 (.inr rfl)) n).hom c = 0) : c = 0 := by
  refine eq_zero_of_cohomologyMap_subtypeVal_eq_zero_of_isClopen isClopen_top ?_ ?_
  · have : ContinuousMap.subtypeVal (top (Y := Y)) =
        (endIncl 1 (.inr rfl)).comp (endsFst.comp (ContinuousMap.subtypeVal top)) := by
      ext p
      · rfl
      · exact congrArg Subtype.val p.property
    rw [this, cohomologyMap_comp_apply, h₁, map_zero]
  · have : ContinuousMap.subtypeVal (top (Y := Y))ᶜ =
        (endIncl 0 (.inl rfl)).comp (endsFst.comp (ContinuousMap.subtypeVal topᶜ)) := by
      ext p
      · rfl
      · have h := p.val.property.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        exact congrArg Subtype.val (h.resolve_right p.property)
    rw [this, cohomologyMap_comp_apply, h₀, map_zero]

/-- The cylinder deforms onto its bottom: `(y, t) ↦ (y, 0)` is homotopic to the identity. -/
private lemma homotopic_bottom :
    (((ContinuousMap.id Y).prodMk (ContinuousMap.const Y (0 : I))).comp
      ContinuousMap.fst).Homotopic (ContinuousMap.id (Y × I)) :=
  ⟨{ toFun := fun p ↦ (p.2.1, ⟨p.1 * p.2.2, unitInterval.mul_mem p.1.property p.2.2.property⟩)
     continuous_toFun := by fun_prop
     map_zero_left := fun p ↦ Prod.ext rfl (Subtype.ext (zero_mul _))
     map_one_left := fun p ↦ Prod.ext rfl (Subtype.ext (one_mul _)) }⟩

variable (R Λ Y) in
/-- The **suspension class** `u ∈ H¹(Y × I, Y × {0, 1}; Λ)` of the cylinder over `Y`: the image
under the connecting morphism of the class in `H⁰(Y × {0, 1}; Λ)` of the function equal to `1` on
the top `Y × {1}` and to `0` on the bottom `Y × {0}`
(`connectingHom_cohomologyZeroIso_inv_eq_cylinderClass`). -/
def cylinderClass : relativeCohomology R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) 1 :=
  (connectingHom R Λ _ 0).hom (endsClass R Λ Y)

/-- The suspension class is the image under the connecting morphism of the class of any locally
constant function on `Y × {0, 1}` which is `1` on the top `Y × {1}` and `0` on the bottom
`Y × {0}`. -/
theorem connectingHom_cohomologyZeroIso_inv_eq_cylinderClass
    (ψ : LocallyConstant (Set.univ ×ˢ {0, 1} : Set (Y × I)) Λ)
    (hψ : ∀ p, ψ p = if (p : Y × I).2 = 1 then 1 else 0) :
    (connectingHom R Λ _ 0).hom ((cohomologyZeroIso R _ Λ).inv.hom ψ) = cylinderClass R Λ Y := by
  classical
  have : ψ = LocallyConstant.charFn Λ isClopen_top := by
    ext p
    by_cases h : (p : Y × I).2 = 1 <;> simp [hψ, LocallyConstant.coe_charFn, top, h]
  rw [this]
  rfl

end Cylinder

section Suspension

variable {Y : Type u} [TopologicalSpace Y]

variable (R Λ Y) in
/-- The class `v ⌣ e` on the ends `Y × {0, 1}`: `v` on the top and `0` on the bottom. -/
private def topCup (j : ℕ) :
    cohomology R Y Λ j →ₗ[R] cohomology R (Set.univ ×ˢ {0, 1} : Set (Y × I)) Λ j :=
  (cohomologyCup R _ Λ j 0 j (add_zero j)).flip (endsClass R Λ Y) ∘ₗ
    (cohomologyMap R Λ endsFst j).hom

private lemma cohomologyMap_endIncl_zero_topCup {j : ℕ} (v : cohomology R Y Λ j) :
    (cohomologyMap R Λ (endIncl 0 (.inl rfl)) j).hom (topCup R Λ Y j v) = 0 := by
  rw [topCup, LinearMap.comp_apply, LinearMap.flip_apply, cohomologyMap_cohomologyCup,
    cohomologyMap_endIncl_endsFst, cohomologyMap_endIncl_zero_endsClass, map_zero]

private lemma cohomologyMap_endIncl_one_topCup {j : ℕ} (v : cohomology R Y Λ j) :
    (cohomologyMap R Λ (endIncl 1 (.inr rfl)) j).hom (topCup R Λ Y j v) = v := by
  rw [topCup, LinearMap.comp_apply, LinearMap.flip_apply, cohomologyMap_cohomologyCup,
    cohomologyMap_endIncl_endsFst, cohomologyMap_endIncl_one_endsClass,
    cohomologyCup_cohomologyOne]

/-- Cup product with the suspension class is, up to the sign `(-1) ^ j`, the connecting morphism
applied to `topCup`. -/
private lemma relativeCohomologyCup_cylinderClass_eq (j : ℕ) (v : cohomology R Y Λ j) :
    relativeCohomologyCup R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) j 1 (j + 1) rfl
        ((cohomologyMap R Λ ContinuousMap.fst j).hom v) (cylinderClass R Λ Y) =
      (-1 : ℤ) ^ j • (connectingHom R Λ _ j).hom (topCup R Λ Y j v) := by
  rw [topCup, LinearMap.comp_apply, LinearMap.flip_apply, endsFst, cohomologyMap_comp_apply,
    connectingHom_cohomologyCup, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rfl

/-- Restricting to the ends a class pulled back from `Y` is pulling it back along
`Y × {0, 1} → Y`. -/
private lemma cohomologyMap_subtypeVal_cohomologyMap_fst {n : ℕ} (w : cohomology R Y Λ n) :
    (cohomologyMap R Λ (ContinuousMap.subtypeVal (Set.univ ×ˢ {0, 1} : Set (Y × I))) n).hom
      ((cohomologyMap R Λ ContinuousMap.fst n).hom w) = (cohomologyMap R Λ endsFst n).hom w :=
  (cohomologyMap_comp_apply _ _ _ _ _ w).symm

/-- The pullback along `Y × {0, 1} → Y` kills no class: it is split by either end. -/
private lemma eq_zero_of_cohomologyMap_endsFst_eq_zero {n : ℕ} {w : cohomology R Y Λ n}
    (hw : (cohomologyMap R Λ (endsFst (Y := Y)) n).hom w = 0) : w = 0 := by
  rw [← cohomologyMap_endIncl_endsFst (R := R) 0 (.inl rfl) w, hw, map_zero]

variable [CompactSpace Y]

/-- Every class of the compact cylinder is pulled back from `Y`, through the deformation of the
cylinder onto its bottom. -/
private lemma cohomologyMap_fst_cohomologyMap_bottom {n : ℕ} (a : cohomology R (Y × I) Λ n) :
    (cohomologyMap R Λ ContinuousMap.fst n).hom ((cohomologyMap R Λ
      ((ContinuousMap.id Y).prodMk (ContinuousMap.const Y (0 : I))) n).hom a) = a := by
  rw [← cohomologyMap_comp_apply, cohomologyMap_eq_of_homotopic R Λ homotopic_bottom,
    cohomologyMap_id]
  rfl

/-- If `δ (v ⌣ e) = 0`, then `v ⌣ e` is restricted from the cylinder, hence pulled back from `Y`,
and comparing the two ends gives `v = 0`. -/
private lemma injective_connectingHom_topCup (j : ℕ) :
    Function.Injective ((connectingHom R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) j).hom ∘ₗ
      topCup R Λ Y j) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [LinearMap.comp_apply] at hv
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 (exact_connectingHom R Λ _ j) _ hv
  rw [← cohomologyMap_fst_cohomologyMap_bottom a, cohomologyMap_subtypeVal_cohomologyMap_fst] at ha
  have h₀ := congrArg (cohomologyMap R Λ (endIncl 0 (.inl rfl)) j).hom ha
  have h₁ := congrArg (cohomologyMap R Λ (endIncl 1 (.inr rfl)) j).hom ha
  rw [cohomologyMap_endIncl_endsFst, cohomologyMap_endIncl_zero_topCup] at h₀
  rw [cohomologyMap_endIncl_endsFst, cohomologyMap_endIncl_one_topCup] at h₁
  rw [← h₁, h₀]

/-- The map `Hⁿ(Y × I, Y × {0, 1}; Λ) → Hⁿ(Y × I; Λ)` vanishes: the image of a relative class
restricts to zero on the ends, and it is pulled back from `Y`, on which restriction to an end is
injective. -/
private lemma relativeCohomologyMap_cylinder_apply_eq_zero {n : ℕ}
    (z : relativeCohomology R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) n) :
    (relativeCohomologyMap R Λ _ n).hom z = 0 := by
  have hr : (cohomologyMap R Λ (ContinuousMap.subtypeVal (Set.univ ×ˢ {0, 1} : Set (Y × I)))
      n).hom ((relativeCohomologyMap R Λ _ n).hom z) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
      relativeCochainComplexι_comp_restriction, HomologicalComplex.homologyMap_zero]
    rfl
  generalize (relativeCohomologyMap R Λ _ n).hom z = a at hr ⊢
  rw [← cohomologyMap_fst_cohomologyMap_bottom a, cohomologyMap_subtypeVal_cohomologyMap_fst] at hr
  rw [← cohomologyMap_fst_cohomologyMap_bottom a, eq_zero_of_cohomologyMap_endsFst_eq_zero hr,
    map_zero]

/-- Every relative class is `δ (v ⌣ e)`. By exactness it is `δ b` for a class `b` on the ends, and
`b` is the sum of a class restricted from the cylinder, killed by `δ`, and of
`(b|_top - b|_bottom) ⌣ e`. -/
private lemma surjective_connectingHom_topCup (j : ℕ) :
    Function.Surjective ((connectingHom R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) j).hom ∘ₗ
      topCup R Λ Y j) := by
  intro z
  obtain ⟨b, hbz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (exact_relativeCohomologyMap R Λ _ j) z (relativeCohomologyMap_cylinder_apply_eq_zero z)
  have hbz : (connectingHom R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) j).hom b = z := hbz
  set w := (cohomologyMap R Λ (endIncl 0 (.inl rfl)) j).hom b
  refine ⟨(cohomologyMap R Λ (endIncl 1 (.inr rfl)) j).hom b - w, ?_⟩
  have hb : b = (cohomologyMap R Λ endsFst j).hom w +
      topCup R Λ Y j ((cohomologyMap R Λ (endIncl 1 (.inr rfl)) j).hom b - w) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_cohomologyMap_endIncl_eq_zero ?_ ?_
    · simp only [map_sub, map_add, cohomologyMap_endIncl_endsFst,
        cohomologyMap_endIncl_zero_topCup]
      simp [w]
    · simp only [map_sub, map_add, cohomologyMap_endIncl_endsFst,
        cohomologyMap_endIncl_one_topCup]
      abel
  rw [LinearMap.comp_apply, ← hbz]
  conv_rhs => rw [hb]
  rw [map_add, ← cohomologyMap_subtypeVal_cohomologyMap_fst, ← ConcreteCategory.comp_apply,
    cohomologyMap_subtypeVal_comp_connectingHom]
  simp

/-- **The suspension isomorphism of the cylinder.** For a compact space `Y`, cup product with the
suspension class `u ∈ H¹(Y × I, Y × {0, 1}; Λ)` (`cylinderClass`) of the pullback along the
projection `Y × I → Y` is a bijection `Hʲ(Y; Λ) → H^{j+1}(Y × I, Y × {0, 1}; Λ)` in every
degree `j`. -/
theorem bijective_relativeCohomologyCup_cylinderClass (j : ℕ) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) j 1 (j + 1) rfl
        ((cohomologyMap R Λ ContinuousMap.fst j).hom v) (cylinderClass R Λ Y) := by
  have hΦ : (fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) j 1 (j + 1) rfl
        ((cohomologyMap R Λ ContinuousMap.fst j).hom v) (cylinderClass R Λ Y)) =
      ((connectingHom R Λ _ j).hom ∘ₗ topCup R Λ Y j) ∘ fun v ↦ (-1 : ℤ) ^ j • v := by
    funext v
    rw [relativeCohomologyCup_cylinderClass_eq, Function.comp_apply, map_zsmul]
    rfl
  rw [hΦ]
  exact Function.Bijective.comp
    ⟨injective_connectingHom_topCup j, surjective_connectingHom_topCup j⟩
    (Function.Involutive.bijective fun v ↦ by
      rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul])

variable (R Λ Y) in
/-- **The suspension isomorphism of the cylinder** `Hʲ(Y; Λ) ≃ H^{j+1}(Y × I, Y × ∂I; Λ)`, for a
compact space `Y`: cup product with the suspension class `cylinderClass` of the pullback along the
projection `Y × I → Y`. -/
def cylinderSuspensionEquiv (j : ℕ) :
    cohomology R Y Λ j ≃ₗ[R] relativeCohomology R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) (j + 1) :=
  LinearEquiv.ofBijective
    ((relativeCohomologyCup R Λ _ j 1 (j + 1) rfl).flip (cylinderClass R Λ Y) ∘ₗ
      (cohomologyMap R Λ ContinuousMap.fst j).hom)
    (bijective_relativeCohomologyCup_cylinderClass j)

/-- The suspension isomorphism sends `v` to `p^* v ⌣ u`, for the projection `p : Y × I → Y` and the
suspension class `u`. -/
@[simp]
theorem cylinderSuspensionEquiv_apply (j : ℕ) (v : cohomology R Y Λ j) :
    cylinderSuspensionEquiv R Λ Y j v =
      relativeCohomologyCup R Λ (Set.univ ×ˢ {0, 1} : Set (Y × I)) j 1 (j + 1) rfl
        ((cohomologyMap R Λ ContinuousMap.fst j).hom v) (cylinderClass R Λ Y) :=
  (rfl)

end Suspension

end TauCeti.AlexanderSpanier
