/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ApproximateUnit
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Basic
import TauCeti.Analysis.Normed.Ring.ApproximateUnit

/-!
# Exactness passes to C*-subalgebras and closed ideals

If `A` is an exact C*-algebra (`TauCeti.CStarAlgebra.IsExact`) and `ι : D → A` is an injective
star homomorphism, then `D` is exact (`TauCeti.CStarAlgebra.IsExact.of_injective`). In particular
C*-subalgebras (Blackadar IV.3.4.3) and closed ideals of exact C*-algebras are exact.

The proof rests on a statement that holds without exactness
(`TauCeti.MinTensorProduct.mem_range_map_starAlgHom_of_map_mem`): for a closed ideal `J` of `B`, an
element `y ∈ D ⊗min B` whose image in `A ⊗min B` lies in `A ⊗min J` already lies in `D ⊗min J`.
Let `d`, `f` and `e` run through approximate units of `D`, `B` and `J`. Then
`y (d ⊗ f) → y` (`TauCeti.MinTensorProduct.tendsto_mul_of_tmul_approximateUnit`), while
`x (a ⊗ (f - e)) → 0` uniformly in contractions `a ∈ A` for every `x ∈ A ⊗min J`. Since
`ι ⊗ id` is isometric, `y (d ⊗ e) → y`, and every `y (d ⊗ e)` lies in `D ⊗min J`
(`TauCeti.MinTensorProduct.mul_of_tmul_mem_range_map_starAlgHom`), which is closed.

## Main statements

* `TauCeti.MinTensorProduct.mem_range_map_starAlgHom_of_map_mem`: for injective `ι : D → A`,
  an element of `D ⊗min B` whose image in `A ⊗min B` lies in `A ⊗min J` comes from
  `D ⊗min J`, the nontrivial inclusion `(D ⊗min B) ∩ (A ⊗min J) ⊆ D ⊗min J` inside `A ⊗min B`.
* `TauCeti.CStarAlgebra.IsExact.of_injective`: exactness passes along injective star
  homomorphisms.
* `TauCeti.CStarAlgebra.IsExact.nonUnitalStarSubalgebra`,
  `TauCeti.CStarAlgebra.IsExact.twoSidedIdeal`: closed C*-subalgebras and closed ideals of exact
  C*-algebras are exact.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, IV.3.4.3.
-/

public section

open Filter TensorProduct Topology
open scoped CStarAlgebra

universe w

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct
open _root_.CStarAlgebra (approximateUnit increasingApproximateUnit)

variable {D A B : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B]

variable (J : TwoSidedIdeal B) [IsClosed (J : Set B)]

/-- `D ⊗min J` is a right ideal for the elements `d ⊗ e`, `e ∈ J`: `y (d ⊗ e) ∈ D ⊗min J` for every
`y ∈ D ⊗min B`. -/
theorem mul_of_tmul_mem_range_map_starAlgHom (y : MinTensorProduct D B) (d : D) (e : J) :
    y * of (minCStarTensorNorm D B) (d ⊗ₜ (e : B)) ∈
      Set.range (map (NonUnitalStarAlgHom.id ℂ D) J.starAlgHom) := by
  refine CStarTensorProduct.induction_on y
    ((map _ _).isClosed_setRange.preimage (continuous_id.mul continuous_const)) fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    exact ⟨of _ ((a * d) ⊗ₜ ⟨b * e, J.mul_mem_left b _ e.property⟩), by
      simp [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]⟩
  | add t t' ht ht' =>
    obtain ⟨u, hu⟩ := ht
    obtain ⟨u', hu'⟩ := ht'
    exact ⟨u + u', by simp [hu, hu', add_mul]⟩

/-- For `x ∈ A ⊗min J`, `x (ι d ⊗ (f - e)) → 0` along approximate units `d` of `D`, `f` of `B` and
`e` of `J`. -/
private theorem tendsto_mul_of_tmul_sub_approximateUnit [PartialOrder D] [StarOrderedRing D]
    [PartialOrder B] [StarOrderedRing B] [PartialOrder J] [StarOrderedRing J] (ι : D →⋆ₙₐ[ℂ] A)
    {x : MinTensorProduct A B}
    (hx : x ∈ Set.range (map (NonUnitalStarAlgHom.id ℂ A) J.starAlgHom)) :
    Tendsto (fun q : D × B × J ↦
        x * of (minCStarTensorNorm A B) (ι q.1 ⊗ₜ (q.2.1 - (q.2.2 : B))))
      (approximateUnit D ×ˢ (approximateUnit B ×ˢ approximateUnit J)) (𝓝 0) := by
  have hev := (increasingApproximateUnit D).eventually_norm.prod_mk
    ((increasingApproximateUnit B).eventually_norm.prod_mk
      (increasingApproximateUnit J).eventually_norm)
  have hbd : ∀ᶠ q : D × B × J in approximateUnit D ×ˢ (approximateUnit B ×ˢ approximateUnit J),
      ‖of (minCStarTensorNorm A B) (ι q.1 ⊗ₜ (q.2.1 - (q.2.2 : B)))‖ ≤ 2 := by
    filter_upwards [hev] with q hq
    rw [norm_of_tmul]
    have h1 : ‖ι q.1‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le ι q.1).trans hq.1
    have h2 : ‖q.2.1 - (q.2.2 : B)‖ ≤ 2 := by
      calc ‖q.2.1 - (q.2.2 : B)‖ ≤ ‖q.2.1‖ + ‖(q.2.2 : B)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hq.2.1 (by simpa using hq.2.2)
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (ι q.1), norm_nonneg (q.2.1 - (q.2.2 : B))]
  rw [range_map] at hx
  refine tendsto_mul_of_mem_closure (L := fun _ ↦ 0) hbd continuous_const ?_ hx
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul a j =>
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hj : Tendsto (fun q : D × B × J ↦ (j : B) * q.2.1 - (j : B) * (q.2.2 : B))
        (approximateUnit D ×ˢ (approximateUnit B ×ˢ approximateUnit J)) (𝓝 0) := by
      have hsnd := tendsto_snd (f := approximateUnit D)
        (g := approximateUnit B ×ˢ approximateUnit J)
      have hf := ((increasingApproximateUnit B).tendsto_mul_left (j : B)).comp
        (tendsto_fst.comp hsnd)
      have he := (continuous_subtypeVal.tendsto j).comp
        (((increasingApproximateUnit J).tendsto_mul_left j).comp (tendsto_snd.comp hsnd))
      simpa using hf.sub he
    refine squeeze_zero_norm' ?_ ((tendsto_norm_zero.comp hj).const_mul ‖a‖ |>.trans
      (by simp))
    filter_upwards [hev] with q hq
    have h1 : ‖a * ι q.1‖ ≤ ‖a‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        ((NonUnitalStarAlgHom.norm_apply_le ι q.1).trans hq.1))
    simp only [Function.comp_apply, Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, norm_of_tmul, norm_mul, norm_norm,
      NonUnitalStarAlgHom.coe_id, id_eq, TwoSidedIdeal.starAlgHom_apply, mul_sub]
    gcongr
  | add t t' ht ht' => simpa [add_mul] using ht.add ht'

/-- **`(D ⊗min B) ∩ (A ⊗min J) ⊆ D ⊗min J`**: for an injective star homomorphism `ι : D → A` and a
closed ideal `J` of `B`, an element of `D ⊗min B` whose image in `A ⊗min B` lies in `A ⊗min J`
lies in `D ⊗min J`. -/
theorem mem_range_map_starAlgHom_of_map_mem {ι : D →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι)
    {y : MinTensorProduct D B}
    (hy : map ι (NonUnitalStarAlgHom.id ℂ B) y ∈
      Set.range (map (NonUnitalStarAlgHom.id ℂ A) J.starAlgHom)) :
    y ∈ Set.range (map (NonUnitalStarAlgHom.id ℂ D) J.starAlgHom) := by
  let _ : PartialOrder D := _root_.CStarAlgebra.spectralOrder D
  have _ : StarOrderedRing D := _root_.CStarAlgebra.spectralOrderedRing D
  let _ : PartialOrder B := _root_.CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := _root_.CStarAlgebra.spectralOrderedRing B
  let _ : PartialOrder J := _root_.CStarAlgebra.spectralOrder J
  have _ : StarOrderedRing J := _root_.CStarAlgebra.spectralOrderedRing J
  have := (increasingApproximateUnit D).neBot
  have := (increasingApproximateUnit B).neBot
  have := (increasingApproximateUnit J).neBot
  have h1 : Tendsto (fun q : D × B × J ↦ y * of (minCStarTensorNorm D B) (q.1 ⊗ₜ q.2.1))
      (approximateUnit D ×ˢ (approximateUnit B ×ˢ approximateUnit J)) (𝓝 y) := by
    have hp : Tendsto (fun q : D × B × J ↦ (q.1, q.2.1))
        (approximateUnit D ×ˢ (approximateUnit B ×ˢ approximateUnit J))
        (approximateUnit D ×ˢ approximateUnit B) :=
      tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
    have h := (tendsto_mul_of_tmul_approximateUnit y).comp hp
    simpa only [Function.comp_def] using h
  have h2 : Tendsto (fun q : D × B × J ↦
      y * of (minCStarTensorNorm D B) (q.1 ⊗ₜ (q.2.1 - (q.2.2 : B))))
      (approximateUnit D ×ˢ (approximateUnit B ×ˢ approximateUnit J)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (tendsto_mul_of_tmul_sub_approximateUnit J ι hy).norm
    rw [norm_zero] at this
    refine this.congr fun q ↦ ?_
    rw [← norm_map (ψ := NonUnitalStarAlgHom.id ℂ B) hι (fun _ _ h ↦ h), map_mul, map_of_tmul]
    simp
  have h3 : Tendsto (fun q : D × B × J ↦ y * of (minCStarTensorNorm D B) (q.1 ⊗ₜ (q.2.2 : B)))
      (approximateUnit D ×ˢ (approximateUnit B ×ˢ approximateUnit J)) (𝓝 y) := by
    simpa [tmul_sub, mul_sub] using h1.sub h2
  rw [← (map (NonUnitalStarAlgHom.id ℂ D) J.starAlgHom).isClosed_setRange.closure_eq]
  exact mem_closure_of_tendsto h3 (Eventually.of_forall fun q ↦
    mul_of_tmul_mem_range_map_starAlgHom J y q.1 q.2.2)

end MinTensorProduct

namespace CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

variable {D A : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra A]

/-- **Exactness passes along injective star homomorphisms**: if `A` is exact and `ι : D → A` is
an injective star homomorphism, then `D` is exact. -/
theorem IsExact.of_injective [IsExact.{w} A] (ι : D →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι) :
    IsExact.{w} D := by
  refine isExact_iff.2 fun B _ J _ y hy ↦ mem_range_map_starAlgHom_of_map_mem J hι ?_
  refine (IsExact.exact_map (A := A) B J _).1 ?_
  have h : map (NonUnitalStarAlgHom.id ℂ A) (mkStarAlgHom J)
      (map ι (NonUnitalStarAlgHom.id ℂ B) y) =
        map ι (NonUnitalStarAlgHom.id ℂ (B ⧸ J)) (map (NonUnitalStarAlgHom.id ℂ D)
          (mkStarAlgHom J) y) := by
    rw [MinTensorProduct.map_map, MinTensorProduct.map_map]
    simp only [NonUnitalStarAlgHom.id_comp, NonUnitalStarAlgHom.comp_id]
  rw [h, hy, map_zero]

/-- **C*-subalgebras of exact C*-algebras are exact** (Blackadar IV.3.4.3). -/
theorem IsExact.nonUnitalStarSubalgebra [IsExact.{w} A] (S : NonUnitalStarSubalgebra ℂ A)
    [IsClosed (S : Set A)] : IsExact.{w} S :=
  .of_injective (NonUnitalStarSubalgebraClass.subtype S) Subtype.coe_injective

/-- **Closed ideals of exact C*-algebras are exact.** -/
theorem IsExact.twoSidedIdeal [IsExact.{w} A] (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    IsExact.{w} I :=
  .of_injective I.starAlgHom (TwoSidedIdeal.starAlgHom_injective I)

end CStarAlgebra

end TauCeti
