/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.RingTheory.FiniteType.GenericPointLifting

/-!
# Spreading out the triviality of a stabilizer

Let `G` be an affine monoid of finite type over a ring `A`, let `f` be a function on `G` and let `Z`
be a closed subscheme of `G`. If no geometric point of `Z` over the generic point of `Spec A`
besides `1` fixes `f` under right translation, then the same holds over all geometric points of
`Spec A` outside a hypersurface.

The equations `f(x u) = f(x)` depend on all points `x` of `G`, so they are first replaced by
finitely many. Let `L` be an algebraically closed field containing `A`. As `L ⊗ 𝒪(G)` is Noetherian,
finitely many points `x ∈ G(L)` suffice over `L`, and these are defined over a subring `B` of `L` of
finite type over `A`. On the scheme over `B` cut out by these equations, the functions `h - h(1)`
are nilpotent up to a nonzero element of `B`. Finally almost every geometric point of `Spec A` lifts
to a point of `Spec B` at which that element does not vanish.

## Main results

* `TauCeti.exists_ne_zero_forall_eq_one_of_forall_apply_mul_eq`: if the stabilizer of a function in
  a closed subscheme is trivial over the geometric generic point of `Spec A`, then it is trivial
  over all geometric points outside a hypersurface.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV₃*, Publ. Math. IHÉS 28 (1966), §8 and
  §9.5, for the general principles of spreading out.
-/

public section

open scoped TensorProduct
open WithConv

universe u v w x

namespace TauCeti

variable {A : Type u} [CommRing A] {H : Type v} [CommRing H] [Bialgebra A H]

/-- The function `u ↦ f(x u) - f(x)` on the base change to `B` of an affine monoid, for a point `x`
with values in `B`. -/
private noncomputable def translateSub {B : Type*} [CommRing B] [Algebra A B] (f : H)
    (x : WithConv (H →ₐ[A] B)) : B ⊗[A] H :=
  x.ofConv.translatedAlgHom f - x.ofConv f ⊗ₜ 1

private theorem lift_translateSub {B C : Type*} [CommRing B] [Algebra A B] [CommRing C]
    [Algebra A C] (φ : B →ₐ[A] C) (u : WithConv (H →ₐ[A] C)) (f : H) (x : WithConv (H →ₐ[A] B)) :
    Algebra.TensorProduct.lift φ u.ofConv (fun _ _ ↦ .all _ _) (translateSub f x) =
      (AlgHom.mapValue φ x * u).ofConv f - (AlgHom.mapValue φ x).ofConv f := by
  have h : AlgHom.mapValue (Algebra.TensorProduct.lift φ u.ofConv fun _ _ ↦ .all _ _)
      (toConv x.ofConv.translatedAlgHom) = AlgHom.mapValue φ x * u := by
    rw [AlgHom.toConv_translatedAlgHom, map_mul]
    congr 1 <;> ext <;> simp
  rw [← h, translateSub, map_sub]
  simp

/-- The case in which finitely many translations, by points defined over a subring of finite type,
suffice over `L`. -/
private theorem exists_ne_zero_forall_eq_one_aux [Algebra.FiniteType A H]
    {B L : Type*} [CommRing B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.FiniteType A B] [Field L] [IsAlgClosed L] [Algebra A L] [Algebra B L]
    [IsScalarTower A B L] [FaithfulSMul B L]
    (J : Ideal H) (f : H) {ι : Type*} (y : ι → WithConv (H →ₐ[A] B))
    (hL : ∀ u : WithConv (H →ₐ[A] L), J ≤ RingHom.ker (u.ofConv : H →+* L) →
      (∀ i, (AlgHom.mapValue (IsScalarTower.toAlgHom A B L) (y i) * u).ofConv f =
        (AlgHom.mapValue (IsScalarTower.toAlgHom A B L) (y i)).ofConv f) → u = 1) :
    ∃ a : A, a ≠ 0 ∧ ∀ {k : Type x} [Field k] [IsAlgClosed k] [Algebra A k], algebraMap A k a ≠ 0 →
      ∀ u : WithConv (H →ₐ[A] k), J ≤ RingHom.ker (u.ofConv : H →+* k) →
        (∀ x : WithConv (H →ₐ[A] k), (x * u).ofConv f = x.ofConv f) → u = 1 := by
  have : IsDomain B := (FaithfulSMul.algebraMap_injective B L).isDomain
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A B).isDomain
  obtain ⟨T, hT⟩ := ‹Algebra.FiniteType A H›.out
  let I : Ideal (B ⊗[A] H) := Ideal.span (Set.range fun i ↦ translateSub f (y i)) ⊔
    J.map (Algebra.TensorProduct.includeRight : H →ₐ[A] B ⊗[A] H)
  -- A geometric generic point of the closed subscheme cut out by `I` is trivial.
  have hpt (h : H) : ∃ b : B, b ≠ 0 ∧ ∃ n : ℕ,
      b • Ideal.Quotient.mkₐ B I (1 ⊗ₜ (h - algebraMap A H (Coalgebra.counit h))) ^ n = 0 := by
    refine exists_ne_zero_smul_pow_eq_zero_of_forall_algHom_apply_eq_zero L fun φ ↦ ?_
    let u : WithConv (H →ₐ[A] L) := toConv
      (((φ.comp (Ideal.Quotient.mkₐ B I)).restrictScalars A).comp
        Algebra.TensorProduct.includeRight)
    have hφ (z : B ⊗[A] H) : φ (Ideal.Quotient.mkₐ B I z) = Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom A B L) u.ofConv (fun _ _ ↦ .all _ _) z := by
      induction z with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul b h =>
        rw [← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
        simp [u, Algebra.smul_def]
    have h0 {z : B ⊗[A] H} (hz : z ∈ I) : φ (Ideal.Quotient.mkₐ B I z) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
    have hu : u = 1 := by
      refine hL u (fun h hh ↦ h0 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hh))) fun i ↦ ?_
      rw [← sub_eq_zero, ← lift_translateSub, ← hφ]
      exact h0 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    rw [hφ, hu]
    simp
  choose b hb n hn using hpt
  obtain ⟨a, ha, hlift⟩ := exists_ne_zero_forall_exists_algHom_apply_ne_zero (A := A) (B := B)
    (t := ∏ h ∈ T, b h) (Finset.prod_ne_zero_iff.mpr fun h _ ↦ hb h)
  refine ⟨a, ha, fun {k} _ _ _ hk u huJ hu ↦ ?_⟩
  obtain ⟨q, hq⟩ := hlift hk
  let ψ := Algebra.TensorProduct.lift q u.ofConv fun _ _ ↦ .all _ _
  have hψ : I ≤ RingHom.ker (ψ : B ⊗[A] H →+* k) := by
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.map_le_iff_le_comap.mpr fun h hh ↦ ?_)
    · rintro _ ⟨i, rfl⟩
      exact (lift_translateSub q u f (y i)).trans (sub_eq_zero.mpr (hu _))
    · simpa [ψ] using huJ hh
  refine WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top hT fun h hh ↦ ?_)
  have h1 : b h • (1 ⊗ₜ (h - algebraMap A H (Coalgebra.counit h)) : B ⊗[A] H) ^ n h ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk B, map_smul, map_pow, hn]
  have h2 : q (b h) * (u.ofConv h - algebraMap A k (Coalgebra.counit h)) ^ n h = 0 := by
    simpa [ψ, Algebra.smul_def] using hψ h1
  rw [map_prod, Finset.prod_ne_zero_iff] at hq
  simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero ((mul_eq_zero_iff_left (hq h hh)).mp h2)

/-- **Triviality of a stabilizer spreads out.** Let `G` be an affine monoid of finite type over
`A`, let `J` be the ideal of a closed subscheme of `G` and `f` a function on `G`. Suppose
that, over an algebraically closed field `L` containing `A`, the only point of the subscheme that
fixes `f` under right translation is `1`. Then this holds over all algebraically closed fields over
`A` in which a suitable nonzero element of `A` does not vanish. -/
theorem exists_ne_zero_forall_eq_one_of_forall_apply_mul_eq [Algebra.FiniteType A H]
    (L : Type w) [Field L] [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] (J : Ideal H) (f : H)
    (hL : ∀ u : WithConv (H →ₐ[A] L), J ≤ RingHom.ker (u.ofConv : H →+* L) →
      (∀ x : WithConv (H →ₐ[A] L), (x * u).ofConv f = x.ofConv f) → u = 1) :
    ∃ a : A, a ≠ 0 ∧ ∀ {k : Type x} [Field k] [IsAlgClosed k] [Algebra A k], algebraMap A k a ≠ 0 →
      ∀ u : WithConv (H →ₐ[A] k), J ≤ RingHom.ker (u.ofConv : H →+* k) →
        (∀ x : WithConv (H →ₐ[A] k), (x * u).ofConv f = x.ofConv f) → u = 1 := by
  classical
  obtain ⟨T, hT⟩ := ‹Algebra.FiniteType A H›.out
  -- Over the Noetherian ring `L ⊗ H` finitely many translations suffice.
  have : IsNoetherianRing (L ⊗[A] H) := Algebra.FiniteType.isNoetherianRing L _
  let r : WithConv (H →ₐ[A] L) → L ⊗[A] H := translateSub f
  obtain ⟨t, htr, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := L ⊗[A] H)
    (Set.range r)).mp (IsNoetherian.noetherian _)
  choose y hy using fun z : t ↦ htr z.property
  -- These are defined over a subring `B` of `L` of finite type over `A`.
  let B := Algebra.adjoin A (⋃ z : t, (y z).ofConv '' T)
  have hB (z : t) (h : H) : (y z).ofConv h ∈ B := by
    have : (⊤ : Subalgebra A H) ≤ B.comap (y z).ofConv := by
      rw [← hT, Algebra.adjoin_le_iff]
      exact fun h hh ↦ Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨z, h, hh, rfl⟩)
    exact this trivial
  have : Algebra.FiniteType A B := B.fg_iff_finiteType.mp <| Subalgebra.fg_def.mpr
    ⟨_, Set.finite_iUnion fun z ↦ T.finite_toSet.image _, rfl⟩
  have : FaithfulSMul A B := .tower_bot A B L
  let yB (z : t) : WithConv (H →ₐ[A] B) := toConv ((y z).ofConv.codRestrict B (hB z))
  have hyB (z : t) : AlgHom.mapValue B.val (yB z) = y z := by ext; simp [yB]
  refine exists_ne_zero_forall_eq_one_aux (L := L) J f yB fun u huJ hu ↦ hL u huJ fun x ↦ ?_
  let ψ := Algebra.TensorProduct.lift (.id A L) u.ofConv fun _ _ ↦ .all _ _
  have hψ (x : WithConv (H →ₐ[A] L)) : ψ (r x) = (x * u).ofConv f - x.ofConv f := by
    simpa using lift_translateSub (.id A L) u f x
  have hle : Ideal.span (Set.range r) ≤ RingHom.ker (ψ : L ⊗[A] H →+* L) := by
    refine ht.trans_le (Ideal.span_le.mpr fun z hz ↦ ?_)
    have h1 := hψ (y ⟨z, hz⟩)
    rw [hy, ← hyB] at h1
    exact h1.trans (sub_eq_zero.mpr (hu _))
  exact sub_eq_zero.mp ((hψ x).symm.trans (hle (Ideal.subset_span ⟨x, rfl⟩)))

end TauCeti
