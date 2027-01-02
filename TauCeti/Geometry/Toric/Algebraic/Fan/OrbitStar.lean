/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Toric.Algebraic.Regular
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import TauCeti.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Map
import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# The star fan of a cone

For a cone `τ` of a finite fan `Φ` on an integral lattice `i : N →+ V`, the quotient lattice
`N(τ) = N ⧸ N_τ` maps to the quotient real vector space `V(τ) = V ⧸ span τ` as an integral
lattice (`TauCeti.Toric.IsLatticeRational.isIntegralLattice_coneQuotientMap`). The images of the
cones of `Φ` containing `τ` form a finite fan in `V(τ)`, the *star fan*
`TauCeti.Toric.Fan.star`.

Every face of a projected cone comes from a face of the original cone containing `τ`, and the
intersection of two projected cones is the projection of their intersection because both cones
contain `τ` as a face. Salience follows from `span τ ∩ σ = τ`. Regularity is preserved by
passing to the star: an integral basis extending the rays of `σ` sends the rays of `τ` to a
basis of `N_τ`, so the remaining vectors descend to an integral basis of `N(τ)` extending the
rays of the image cone.

## Main declarations

* `TauCeti.Toric.coneQuotientMap`: the induced map `N ⧸ N_τ →+ V ⧸ span τ`.
* `TauCeti.Toric.IsLatticeRational.isIntegralLattice_coneQuotientMap`: this quotient map is an
  integral lattice for any lattice-rational cone in an integral lattice.
* `TauCeti.Toric.Fan.star`: the star fan of a cone in a finite fan.
* `TauCeti.Toric.Fan.mem_star_cones_iff`: characterization of the cones of the star fan.
* `TauCeti.Toric.Fan.IsRegular.star`: the star of a cone in a regular fan is regular.

## References

* W. Fulton, *Introduction to Toric Varieties*, §3.1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §3.1.
* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, §3.
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ τ : PointedCone ℝ V}

/-! ### The quotient lattice of a cone -/

/-- The additive map from the quotient lattice `N ⧸ N_τ` to the quotient real vector space
`V ⧸ span τ` induced by `i`. -/
def coneQuotientMap (i : N →+ V) (τ : PointedCone ℝ V) :
    N ⧸ coneSublattice i τ →+ V ⧸ Submodule.span ℝ (τ : Set V) :=
  QuotientAddGroup.lift (coneSublattice i τ)
    ((Submodule.span ℝ (τ : Set V)).mkQ.toAddMonoidHom.comp i) fun _ hn ↦
      (Submodule.Quotient.mk_eq_zero _).2 (mem_coneSublattice.1 hn)

/-- The quotient lattice map acts on classes by applying `i` and projecting modulo `span τ`. -/
@[simp]
theorem coneQuotientMap_mk (i : N →+ V) (τ : PointedCone ℝ V) (n : N) :
    coneQuotientMap i τ (QuotientAddGroup.mk n) = Submodule.Quotient.mk (i n) :=
  (rfl)

/-- For a lattice-rational cone `τ` in an integral lattice, the quotient map
`N ⧸ N_τ →+ V ⧸ span τ` is an integral lattice. -/
theorem IsLatticeRational.isIntegralLattice_coneQuotientMap
    (hτ : IsLatticeRational i τ) (hi : IsIntegralLattice i) :
    IsIntegralLattice (coneQuotientMap i τ) := by
  have := hi.free
  have := hi.finite
  let S := Submodule.span ℝ (τ : Set V)
  have hfree : Module.Free ℤ (N ⧸ coneSublattice i τ) :=
    free_quotient_coneSublattice
  have hfin : Module.Finite ℤ (N ⧸ coneSublattice i τ) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (coneSublattice i τ)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  refine ⟨hfree, hfin, ?_⟩
  refine IsBaseChange.of_right_exact ℝ (coneSublatticeMap i τ).toIntLinearMap
    i.toIntLinearMap (coneQuotientMap i τ).toIntLinearMap
    (f := (coneSublattice i τ).subtype.toIntLinearMap)
    (f' := S.subtype)
    (g := (QuotientAddGroup.mk' (coneSublattice i τ)).toIntLinearMap)
    (g' := S.mkQ)
    ?_ ?_ (hτ.isIntegralLattice_coneSublatticeMap hi).isBaseChange hi.isBaseChange ?_ ?_ ?_ ?_
  · ext n
    exact (coneSublatticeMap_apply n).symm
  · ext n
    rfl
  · rw [LinearMap.exact_iff]
    ext n
    simp only [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
      QuotientAddGroup.coe_mk', QuotientAddGroup.eq_zero_iff, LinearMap.mem_range]
    exact ⟨fun hn ↦ ⟨⟨n, hn⟩, rfl⟩, by rintro ⟨m, rfl⟩; exact m.property⟩
  · exact QuotientAddGroup.mk'_surjective _
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
  · exact Submodule.mkQ_surjective _

/-! ### Projection of cones modulo a common face -/

/-- A point in the real span of a pointed cone is a difference of two points of the cone. -/
private theorem exists_sub_eq_of_mem_span_cone {x : V} (hx : x ∈ Submodule.span ℝ (τ : Set V)) :
    ∃ t₁ ∈ τ, ∃ t₂ ∈ τ, x = t₁ - t₂ := by
  have hmem : x ∈ Submodule.span ℝ (τ : Set V) := hx
  rw [Submodule.mem_span_iff_exists_finset_subset] at hmem
  obtain ⟨f, t, ht, _, rfl⟩ := hmem
  refine ⟨∑ a ∈ t, (max (f a) 0) • a, τ.sum_mem fun a ha ↦
      PointedCone.smul_mem τ (le_max_right _ _) (ht ha),
    ∑ a ∈ t, (max (-f a) 0) • a, τ.sum_mem fun a ha ↦
      PointedCone.smul_mem τ (le_max_right _ _) (ht ha), ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← sub_smul]
  congr 1
  rcases le_total 0 (f a) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]

/-- The image of a cone containing `τ` as a face under the projection modulo `span τ` is
salient. -/
private theorem salient_map_mkQ_span (hτ : τ.IsFaceOf σ) :
    (σ.map (Submodule.span ℝ (τ : Set V)).mkQ :
      ConvexCone ℝ (V ⧸ Submodule.span ℝ (τ : Set V))).Salient := by
  rintro _ ⟨x, hx, rfl⟩ hx0 ⟨y, hy, hyx⟩
  have hsum : x + y ∈ Submodule.span ℝ (τ : Set V) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (Submodule.span ℝ (τ : Set V)).mkQ (x + y) = 0
    rw [map_add, add_comm]
    exact add_eq_zero_iff_eq_neg.2 hyx
  have hxy : x + y ∈ τ := hτ.mem_of_mem_span (σ.add_mem hx hy) hsum
  have hxτ : x ∈ τ := hτ.mem_of_smul_add_mem hx hy one_pos (by simpa using hxy)
  exact hx0 ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hxτ))

/-- The image of a lattice-rational cone under projection modulo `span τ` is lattice-rational
for the quotient lattice. -/
private theorem isLatticeRational_map_mkQ_span (hσ : IsLatticeRational i σ) :
    IsLatticeRational (coneQuotientMap i τ) (σ.map (Submodule.span ℝ (τ : Set V)).mkQ) := by
  classical
  obtain ⟨s, hs⟩ := isLatticeRational_iff.1 hσ
  refine isLatticeRational_iff.2 ⟨s.image (QuotientAddGroup.mk' (coneSublattice i τ)), ?_⟩
  rw [hs, PointedCone.map, PointedCone.hull, Submodule.map_span, PointedCone.hull]
  congr 1
  rw [Finset.coe_image, Set.image_image, Set.image_image]
  simp only [QuotientAddGroup.coe_mk', coneQuotientMap_mk]
  rfl

/-- The image of a toric cone containing `τ` as a face under projection modulo `span τ` is a
toric cone for the quotient lattice. -/
private theorem isToricCone_map_mkQ_span (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) :
    IsToricCone (coneQuotientMap i τ) (σ.map (Submodule.span ℝ (τ : Set V)).mkQ) :=
  ⟨isLatticeRational_map_mkQ_span hσ.rational, salient_map_mkQ_span hτ⟩

/-- A face `υ` of `σ` containing `τ` projects to a face of the image of `σ` modulo `span τ`. -/
private theorem isFaceOf_map_mkQ_span {υ : PointedCone ℝ V} (hυ : υ.IsFaceOf σ) (hτυ : τ ≤ υ) :
    (υ.map (Submodule.span ℝ (τ : Set V)).mkQ).IsFaceOf
      (σ.map (Submodule.span ℝ (τ : Set V)).mkQ) := by
  let π := (Submodule.span ℝ (τ : Set V)).mkQ
  refine ⟨Submodule.map_mono hυ.le, ?_⟩
  rintro _ _ a ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha ⟨u, hu, huw⟩
  have hdiff : a • x + y - u ∈ Submodule.span ℝ (τ : Set V) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change π (a • x + y - u) = 0
    rw [map_sub, map_add, map_smul]
    exact sub_eq_zero.2 huw.symm
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := exists_sub_eq_of_mem_span_cone hdiff
  have heq : a • x + (y + t₂) = u + t₁ := by
    calc a • x + (y + t₂) = (a • x + y) + t₂ := by abel
      _ = (u + (a • x + y - u)) + t₂ := by abel
      _ = u + (t₁ - t₂) + t₂ := by rw [hsub]
      _ = u + t₁ := by abel
  have hmem : a • x + (y + t₂) ∈ υ := heq ▸ υ.add_mem hu (hτυ ht₁)
  have hyt₂ : y + t₂ ∈ σ := σ.add_mem hy (hυ.le (hτυ ht₂))
  exact ⟨x, hυ.mem_of_smul_add_mem hx hyt₂ ha hmem, rfl⟩

/-- Two cones containing a common face `τ` whose intersection is a face of the first project
modulo `span τ` to cones intersecting in the projection of their intersection. -/
private theorem map_mkQ_span_inf {σ₁ σ₂ : PointedCone ℝ V}
    (h₁ : τ.IsFaceOf σ₁) (h₂ : τ.IsFaceOf σ₂) (hinf : (σ₁ ⊓ σ₂).IsFaceOf σ₁) :
    σ₁.map (Submodule.span ℝ (τ : Set V)).mkQ ⊓ σ₂.map (Submodule.span ℝ (τ : Set V)).mkQ =
      (σ₁ ⊓ σ₂).map (Submodule.span ℝ (τ : Set V)).mkQ := by
  let π := (Submodule.span ℝ (τ : Set V)).mkQ
  refine le_antisymm ?_ (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  rintro _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx⟩⟩
  have hdiff : x₁ - x₂ ∈ Submodule.span ℝ (τ : Set V) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change π (x₁ - x₂) = 0
    rw [map_sub]
    exact sub_eq_zero.2 hx.symm
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := exists_sub_eq_of_mem_span_cone hdiff
  have heq : x₁ + t₂ = x₂ + t₁ := by
    calc x₁ + t₂ = x₂ + (x₁ - x₂) + t₂ := by abel
      _ = x₂ + (t₁ - t₂) + t₂ := by rw [hsub]
      _ = x₂ + t₁ := by abel
  have hmem : x₁ + t₂ ∈ σ₁ ⊓ σ₂ :=
    ⟨σ₁.add_mem hx₁ (h₁.le ht₂), heq ▸ σ₂.add_mem hx₂ (h₂.le ht₁)⟩
  have hx₁inf : x₁ ∈ σ₁ ⊓ σ₂ :=
    hinf.mem_of_smul_add_mem hx₁ (h₁.le ht₂) one_pos (by simpa using hmem)
  exact ⟨x₁, hx₁inf, rfl⟩

/-! ### The star fan -/

namespace Fan

variable (Φ : Fan i)

/-- The *star fan* of a cone `τ` in a finite fan `Φ`, living in the quotient lattice `N ⧸ N_τ`
and quotient space `V ⧸ span τ`. Its cones are the projections of the cones of `Φ` containing
`τ`. -/
def star (τ : PointedCone ℝ V) (hτ : τ ∈ Φ.cones) : Fan (coneQuotientMap i τ) where
  lattice := (Φ.isToricCone hτ).rational.isIntegralLattice_coneQuotientMap Φ.lattice
  cones := (fun σ : PointedCone ℝ V ↦ σ.map (Submodule.span ℝ (τ : Set V)).mkQ) ''
    {σ ∈ Φ.cones | τ ≤ σ}
  finite_cones := (Φ.finite_cones.subset (Set.sep_subset _ _)).image _
  isToricCone := by
    rintro _ ⟨σ, ⟨hσ, hτσ⟩, rfl⟩
    have hτface : τ.IsFaceOf σ := by
      simpa only [inf_eq_left.2 hτσ] using Φ.inf_isFaceOf_right hτ hσ
    exact isToricCone_map_mkQ_span (Φ.isToricCone hσ) hτface
  mem_of_isFaceOf := by
    rintro _ ξ ⟨σ, ⟨hσ, hτσ⟩, rfl⟩ hξ
    let π := (Submodule.span ℝ (τ : Set V)).mkQ
    let υ : PointedCone ℝ V := σ ⊓ ξ.comap π
    have hυσ : υ.IsFaceOf σ :=
      ⟨inf_le_left, fun {x y a} hx hy ha hxy ↦
        ⟨hx, hξ.mem_of_smul_add_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha (by simpa [υ, π] using hxy.2)⟩⟩
    have hτυ : τ ≤ υ := fun x hx ↦
      ⟨hτσ hx, by
        change π x ∈ ξ
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)]
        exact ξ.zero_mem⟩
    have hυeq : υ.map π = ξ :=
      Submodule.map_inf_eq_map_inf_comap.symm.trans (inf_eq_right.2 hξ.le)
    exact ⟨υ, ⟨Φ.mem_of_isFaceOf hσ hυσ, hτυ⟩, hυeq⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ₁, ⟨hσ₁, hτσ₁⟩, rfl⟩ ⟨σ₂, ⟨hσ₂, hτσ₂⟩, rfl⟩
    have hτ₁ : τ.IsFaceOf σ₁ := by
      simpa only [inf_eq_left.2 hτσ₁] using Φ.inf_isFaceOf_right hτ hσ₁
    have hτ₂ : τ.IsFaceOf σ₂ := by
      simpa only [inf_eq_left.2 hτσ₂] using Φ.inf_isFaceOf_right hτ hσ₂
    have hinf : (σ₁ ⊓ σ₂).IsFaceOf σ₁ := Φ.inf_isFaceOf_left hσ₁ hσ₂
    rw [map_mkQ_span_inf hτ₁ hτ₂ hinf]
    exact isFaceOf_map_mkQ_span hinf (le_inf hτσ₁ hτσ₂)

/-- The cones of the star fan of `τ` are precisely the projections of the cones of `Φ` containing
`τ`. -/
@[simp]
theorem mem_star_cones_iff {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones)
    {ξ : PointedCone ℝ (V ⧸ Submodule.span ℝ (τ : Set V))} :
    ξ ∈ (Φ.star τ hτ).cones ↔
      ∃ σ ∈ Φ.cones, τ ≤ σ ∧ σ.map (Submodule.span ℝ (τ : Set V)).mkQ = ξ := by
  simp only [star, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

/-- When `τ` is the hull of the image of a subset `S` of a `ℤ`-basis `b` under an integral
lattice `i`, its cone sublattice is the `ℤ`-span of `b '' S`. -/
private theorem coneSublattice_eq_span_of_hull {n : ℕ} (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin n) ℤ N) (S : Set (Fin n))
    (hτ_eq : PointedCone.hull ℝ (i '' (b '' S)) = τ) :
    coneSublattice i τ = (Submodule.span ℤ (b '' S)).toAddSubgroup := by
  ext x
  rw [mem_coneSublattice, ← hτ_eq, PointedCone.hull, Submodule.span_span_of_tower]
  constructor
  · intro hx
    have hxb := b.sum_repr x
    rw [← hxb, map_sum] at hx
    simp_rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at hx
    have hli := hi.linearIndependent_basis b
    have hzero : ∀ j ∉ S, b.repr x j = 0 := by
      intro j hj
      have hmem : ∑ k, ((b.repr x k : ℤ) : ℝ) • i (b k) ∈
          Submodule.span ℝ ((fun k ↦ i (b k)) '' S) := by
        simpa only [Set.image_image] using hx
      rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
      obtain ⟨l, hl, hleq⟩ := hmem
      rw [Finsupp.linearCombination_apply] at hleq
      have heq := (Fintype.linearIndependent_iff.1 hli)
        (fun k ↦ (l k : ℝ) - ((b.repr x k : ℤ) : ℝ)) (by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
          rw [sub_eq_zero]
          exact (Finsupp.sum_fintype l (fun k a ↦ a • i (b k))
            (fun k ↦ zero_smul ℝ (i (b k)))).symm.trans hleq)
      have hlj : l j = 0 := by
        by_contra hne
        exact hj (hl (Finsupp.mem_support_iff.2 hne))
      have hkj := heq j
      rw [hlj, zero_sub, neg_eq_zero] at hkj
      exact_mod_cast hkj
    rw [← hxb]
    exact Submodule.sum_mem _ fun k _ ↦ by
      by_cases hk : k ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
      · simp [hzero k hk]
  · intro hx
    rw [Submodule.mem_toAddSubgroup] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact Submodule.subset_span ⟨b j, ⟨j, hj, rfl⟩, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => simpa [map_add] using Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      simpa [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] using Submodule.smul_mem _ (a : ℝ) hy

/-- The images of the basis vectors indexed by `Sᶜ` are linearly independent in
`N ⧸ coneSublattice i τ` when `coneSublattice i τ = span ℤ (b '' S)`. -/
private theorem linearIndependent_quotient_compl {n : ℕ} (b : Module.Basis (Fin n) ℤ N)
    (S : Set (Fin n))
    (hS_span : coneSublattice i τ = (Submodule.span ℤ (b '' S)).toAddSubgroup) :
    LinearIndependent ℤ (fun j : {j : Fin n // j ∉ S} ↦
      (QuotientAddGroup.mk (b j.val) : N ⧸ coneSublattice i τ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : QuotientAddGroup.mk (∑ k : {j : Fin n // j ∉ S}, c k • b k.val) =
      (0 : N ⧸ coneSublattice i τ) := by
    simpa using hc
  have hmem : ∑ k : {j : Fin n // j ∉ S}, c k • b k.val ∈ Submodule.span ℤ (b '' S) :=
    (Submodule.mem_toAddSubgroup _).1 (hS_span ▸ (QuotientAddGroup.eq_zero_iff _).1 h0)
  have hlin : Finsupp.linearCombination ℤ b
      (∑ k : {j : Fin n // j ∉ S}, Finsupp.single k.val (c k)) =
      ∑ k : {j : Fin n // j ∉ S}, c k • b k.val := by
    simp [map_sum]
  rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨l, hl, hleq⟩ := hmem
  have hinj := congrArg (fun f : Fin n →₀ ℤ ↦ f j.val)
    (b.linearIndependent.finsuppLinearCombination_injective (hleq.trans hlin.symm))
  have hlj : l j.val = 0 := by
    by_contra hne
    exact j.property (hl (Finsupp.mem_support_iff.2 hne))
  have hsumj : (∑ k : {j : Fin n // j ∉ S}, Finsupp.single k.val (c k)) j.val = c j := by
    rw [← FunLike.evalAddMonoidHom_apply (Fin n →₀ ℤ) j.val, map_sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; exact Finsupp.single_eq_of_ne (fun h ↦ hk (Subtype.ext h.symm))
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hlj, hsumj] at hinj
  exact hinj.symm

/-- The images of the basis vectors indexed by `Sᶜ` span `N ⧸ coneSublattice i τ` when
`coneSublattice i τ = span ℤ (b '' S)`. -/
private theorem top_le_span_quotient_compl {n : ℕ} (b : Module.Basis (Fin n) ℤ N)
    (S : Set (Fin n))
    (hS_span : coneSublattice i τ = (Submodule.span ℤ (b '' S)).toAddSubgroup) :
    ⊤ ≤ Submodule.span ℤ (Set.range fun j : {j : Fin n // j ∉ S} ↦
      (QuotientAddGroup.mk (b j.val) : N ⧸ coneSublattice i τ)) := by
  classical
  intro q _
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let v : {j : Fin n // j ∉ S} → N ⧸ coneSublattice i τ :=
    fun j ↦ QuotientAddGroup.mk (b j.val)
  have hmk : QuotientAddGroup.mk x =
      ∑ k : Fin n, b.repr x k • (QuotientAddGroup.mk (b k) : N ⧸ coneSublattice i τ) := by
    conv_lhs => rw [← b.sum_repr x]
    exact map_sum (QuotientAddGroup.mk' (coneSublattice i τ)) _ _
  have hsplit : QuotientAddGroup.mk x = ∑ k : {j : Fin n // j ∉ S}, b.repr x k.val • v k := by
    rw [hmk]; symm
    calc ∑ k : {j : Fin n // j ∉ S}, b.repr x k.val • v k
        = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ∉ S),
            b.repr x k • (QuotientAddGroup.mk (b k) : N ⧸ coneSublattice i τ) :=
          (Finset.sum_subtype (Finset.univ.filter fun k : Fin n ↦ k ∉ S)
            (p := fun k : Fin n ↦ k ∉ S) (fun _ ↦ by simp)
            (fun k ↦ b.repr x k • (QuotientAddGroup.mk (b k) : N ⧸ coneSublattice i τ))).symm
      _ = ∑ k : Fin n,
            b.repr x k • (QuotientAddGroup.mk (b k) : N ⧸ coneSublattice i τ) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
          have hkS : k ∈ S := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] using hk
          have hzero : (QuotientAddGroup.mk (b k) : N ⧸ coneSublattice i τ) = 0 :=
            (QuotientAddGroup.eq_zero_iff _).2 (hS_span.symm ▸ Submodule.subset_span ⟨k, hkS, rfl⟩)
          simp [hzero]
  rw [hsplit]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A regular cone expressed as the hull of `i '' (b '' R)` for a `ℤ`-basis `b` satisfies
`hull (i '' (b '' {j ∈ R | i (b j) ∈ τ})) = τ` for any face `τ`. -/
private theorem face_eq_hull_basis_subset {n : ℕ} (b : Module.Basis (Fin n) ℤ N)
    (R : Set (Fin n)) (hσ_eq : PointedCone.hull ℝ (i '' (b '' R)) = σ) (hτσ : τ.IsFaceOf σ) :
    PointedCone.hull ℝ (i '' (b '' {j ∈ R | i (b j) ∈ τ})) = τ := by
  refine ((hτσ.eq_hull_inter_of_eq_hull hσ_eq.symm).trans ?_).symm
  congr 1
  ext v
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, ⟨j, hj, rfl⟩, rfl⟩, hvτ⟩
    exact ⟨b j, ⟨j, ⟨hj, hvτ⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, ⟨hj, hjτ⟩, rfl⟩, rfl⟩
    exact ⟨⟨b j, ⟨j, hj, rfl⟩, rfl⟩, hjτ⟩

/-- A regular cone containing a face `τ` projects to a regular cone in `V ⧸ span τ` for the
quotient lattice `N ⧸ N_τ`. -/
private theorem isRegularCone_map_mkQ_span (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) (hτ : IsLatticeRational i τ) (hτσ : τ.IsFaceOf σ) :
    IsRegularCone (coneQuotientMap i τ) (σ.map (Submodule.span ℝ (τ : Set V)).mkQ) := by
  classical
  obtain ⟨n, b, r, hb⟩ := hσ.exists_basis
  have hσ_eq : PointedCone.hull ℝ (i '' (b '' Set.range r)) = σ := by
    have heq :
        i '' (b '' Set.range r) = i '' Set.range (primitiveGenerator hi hσ.toIsToricCone) := by
      ext v
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨_, ⟨ρ, rfl⟩, rfl⟩, rfl⟩
        exact ⟨b (r ρ), ⟨ρ, ((hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi
          hσ.toIsToricCone).symm⟩, rfl⟩
      · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
        exact ⟨b (r ρ), ⟨r ρ, ⟨ρ, rfl⟩, rfl⟩,
          congrArg i ((hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi hσ.toIsToricCone)⟩
    rw [heq]
    exact hσ.toIsToricCone.hull_primitiveGenerator hi
  let S : Set (Fin n) := {j ∈ Set.range r | i (b j) ∈ τ}
  let T : Set (Fin n) := {j ∈ Set.range r | i (b j) ∉ τ}
  have hS_span := coneSublattice_eq_span_of_hull hi b S
    (face_eq_hull_basis_subset b (Set.range r) hσ_eq hτσ)
  let b' := Module.Basis.mk (linearIndependent_quotient_compl b S hS_span)
    (top_le_span_quotient_compl b S hS_span)
  let A : Set {j : Fin n // j ∉ S} := {j | j.val ∈ T}
  have hcone_eq : σ.map (Submodule.span ℝ (τ : Set V)).mkQ =
      PointedCone.hull ℝ (coneQuotientMap i τ '' (b' '' A)) := by
    rw [← hσ_eq, PointedCone.map, PointedCone.hull, Submodule.map_span, PointedCone.hull]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      by_cases hjτ : i (b j) ∈ τ
      · rw [LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hjτ)]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨b' ⟨j, fun h ↦ hjτ h.2⟩, ⟨⟨j, fun h ↦ hjτ h.2⟩,
          ⟨hj, hjτ⟩, rfl⟩, by simp [b', coneQuotientMap_mk]⟩
    · rintro _ ⟨_, ⟨j, hjT, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨i (b j.val), ⟨b j.val, ⟨j.val, hjT.1, rfl⟩, rfl⟩, by
        simp [b', coneQuotientMap_mk]⟩
  rw [hcone_eq]
  exact isRegularCone_hull_image_basis (hτ.isIntegralLattice_coneQuotientMap hi) b' A

/-- The star fan of a cone in a regular fan is regular. -/
theorem IsRegular.star (hΦ : Φ.IsRegular) {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) :
    (Φ.star τ hτ).IsRegular := by
  rw [Fan.isRegular_iff]
  intro ξ hξ
  obtain ⟨σ, hσ, hτσ, rfl⟩ := (Φ.mem_star_cones_iff hτ).1 hξ
  have hτface : τ.IsFaceOf σ := by
    simpa only [inf_eq_left.2 hτσ] using Φ.inf_isFaceOf_right hτ hσ
  exact isRegularCone_map_mkQ_span Φ.lattice (Fan.isRegular_iff.1 hΦ σ hσ)
    (Φ.isToricCone hτ).rational hτface

end Fan

end TauCeti.Toric
