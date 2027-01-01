/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.RingTheory.FiniteType.GenericPointLifting

/-!
# Spreading out separating parabolic semi-invariants

Let `G` be an affine group of finite type over a domain `A` with fraction field `K`, and let `λ` be
a cocharacter of `G`. If the generic fibre `G_K` has a separating parabolic semi-invariant function
for `λ`, then so does `G_B` for every `A`-algebra `B` in which a suitable nonzero element of `A` is
invertible
(`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.exists_ne_zero_forall_baseChange`).

Over `K` such a function exists as soon as `G_K` is smooth and `P(λ)` is a parabolic subgroup of
`G_K` (`TauCeti.Cocharacter.exists_isSeparatingParabolicSemiInvariant`). So one obtains
semi-invariant functions over `A[1/a]`, and on the fibres of positive characteristic, from the
theory of parabolic subgroups over the field `K` alone.

The rules for `f(g p)` and `f(λ(s) g)` are identities in algebras over `A`, at the universal points
of `G × P(λ)` and of `𝔾ₘ × G`. If such an identity holds over `K`, the difference of its two sides
is killed by a nonzero element of `A`.

The separation property says that a closed subscheme of `U(-λ)`, the stabilizer of `f`, has no
geometric point besides `1`. The equations `f(x u) = f(x)` depend on all points `x` of `G`, so they
are first replaced by finitely many
(`TauCeti.exists_ne_zero_forall_eq_one_of_forall_apply_mul_eq`). Let `L` be an algebraic closure of
`K`. As `L ⊗ 𝒪(G)` is Noetherian, finitely many points `x ∈ G(L)` suffice over `L`, and these are
defined over a subring `B` of `L` of finite type over `A`. On the scheme over `B` cut out by these
equations, the functions `h - h(1)` are nilpotent up to a nonzero element of `B`. Finally almost
every geometric point of `Spec A` lifts to a point of `Spec B` at which that element does not
vanish.

## Main results

* `TauCeti.exists_ne_zero_forall_eq_one_of_forall_apply_mul_eq`: if the stabilizer of a function in
  a closed subscheme is trivial over the geometric generic point of `Spec A`, then it is trivial
  over all geometric points outside a hypersurface.
* `TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.exists_ne_zero_forall_baseChange`:
  separating parabolic semi-invariants spread out from the generic fibre.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV₃*, Publ. Math. IHÉS 28 (1966), §8 and
  §9.5, for the general principles of spreading out.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 13.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter

universe u v w x

namespace TauCeti

section Translation
variable {A : Type u} [CommRing A] {H : Type v} [CommRing H] [Bialgebra A H]

/-- The function `u ↦ f(x u) - f(x)` on the base change to `B` of an affine monoid, for a point `x`
with values in `B`. -/
private noncomputable def translateSub {B : Type*} [CommRing B] [Algebra A B] (f : H)
    (x : WithConv (H →ₐ[A] B)) : B ⊗[A] H :=
  Algebra.TensorProduct.map x.ofConv (.id A H) (Coalgebra.comul (R := A) f) - x.ofConv f ⊗ₜ 1

private theorem lift_translateSub {B C : Type*} [CommRing B] [Algebra A B] [CommRing C]
    [Algebra A C] (φ : B →ₐ[A] C) (u : WithConv (H →ₐ[A] C)) (f : H) (x : WithConv (H →ₐ[A] B)) :
    Algebra.TensorProduct.lift φ u.ofConv (fun _ _ ↦ .all _ _) (translateSub f x) =
      (AlgHom.mapValue φ x * u).ofConv f - (AlgHom.mapValue φ x).ofConv f := by
  rw [translateSub, map_sub, AlgHom.convMul_apply]
  congr 1
  · generalize Coalgebra.comul (R := A) f = z
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  · simp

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

end Translation

namespace Cocharacter

variable {A : Type u} [CommRing A] {H : Type u} [CommRing H] [HopfAlgebra A H]
  {l : H →ₐc[A] LaurentPolynomial A}

/-- The function `c ⊗ h` on the base change of `G` to `B`, where `c` is inverse to `h(1)`, is a
separating parabolic semi-invariant exactly when `h` satisfies the corresponding homogeneous
identities at the points of `G` with values in `B`-algebras. -/
private theorem isSeparatingParabolicSemiInvariant_tmul_iff {B : Type u} [CommRing B] [Algebra A B]
    {c : B} {h : H} (hc : c * algebraMap A B (Coalgebra.counit h) = 1) :
    IsSeparatingParabolicSemiInvariant (l.baseChangeCocharacter B) (c ⊗ₜ h) ↔
      (∀ {C : Type u} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
        (g : WithConv (H →ₐ[A] C)) {p : WithConv (H →ₐ[A] C)}, p ∈ parabolic C l →
          algebraMap A C (Coalgebra.counit h) * (g * p).ofConv h = g.ofConv h * p.ofConv h) ∧
      (∀ {C : Type u} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] (s : Cˣ)
        (g : WithConv (H →ₐ[A] C)),
          algebraMap A C (Coalgebra.counit h) * (pointsHom C l s * g).ofConv h =
            (pointsHom C l s).ofConv h * g.ofConv h) ∧
      (∀ {k : Type u} [Field k] [Algebra A k] [Algebra B k] [IsScalarTower A B k] [IsAlgClosed k]
        {u : WithConv (H →ₐ[A] k)}, u ∈ unipotent k l.oppositeCocharacter →
          (∀ x : WithConv (H →ₐ[A] k), (x * u).ofConv h = x.ofConv h) → u = 1) := by
  let b {C : Type u} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] :=
    AlgHom.baseChangePointsMulEquiv (k := A) (K := B) (A := H) (R := C)
  have hb {C : Type u} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
      (g : WithConv (H →ₐ[A] C)) : (b g).ofConv (c ⊗ₜ h) = algebraMap B C c * g.ofConv h := by
    simp [b, Algebra.smul_def]
  have hcC {C : Type u} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] :
      algebraMap B C c * algebraMap A C (Coalgebra.counit h) = 1 := by
    rw [IsScalarTower.algebraMap_apply A B C, ← map_mul, hc, map_one]
  have hmul {C : Type u} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
      (x y z : C) : algebraMap B C c * x = algebraMap B C c * y * (algebraMap B C c * z) ↔
        algebraMap A C (Coalgebra.counit h) * x = y * z := by
    have hu := IsUnit.of_mul_eq_one _ (hcC (C := C))
    rw [mul_mul_mul_comm, mul_assoc, hu.mul_right_inj, ← hu.mul_right_inj (c := y * z),
      ← mul_assoc _ _ x, hcC, one_mul]
  constructor
  · refine fun hf ↦ ⟨fun g p hp ↦ ?_, fun s g ↦ ?_, fun {k} _ _ _ _ _ u hu h ↦ ?_⟩
    · rw [← hmul (C := _), ← hb, ← hb, ← hb, map_mul]
      exact hf.apply_mul_of_mem_parabolic _
        ((baseChangePointsMulEquiv_mem_parabolic_iff l p).mpr hp)
    · rw [← hmul (C := _), ← hb, ← hb, ← hb, map_mul, baseChangePointsMulEquiv_pointsHom]
      exact hf.apply_pointsHom_mul s _
    · refine b.injective ((hf.eq_one_of_forall_apply_mul_eq ?_ fun x ↦ ?_).trans (map_one b).symm)
      · rw [BialgHom.oppositeCocharacter_baseChangeCocharacter]
        exact (baseChangePointsMulEquiv_mem_unipotent_iff _ u).mpr hu
      · obtain ⟨x, rfl⟩ := b.surjective x
        rw [← map_mul, hb, hb, h]
  · rintro ⟨h2, h3, h4⟩
    have hA (C : Type u) [CommRing C] [Algebra B C] : ∃ _ : Algebra A C, IsScalarTower A B C :=
      let _ : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
      ⟨inferInstance, .of_algebraMap_eq fun _ ↦ rfl⟩
    refine ⟨by simpa [Algebra.smul_def, mul_comm] using hc, fun {C} _ _ g p hp ↦ ?_,
      fun {C} _ _ s g ↦ ?_, fun {k} _ _ _ u hu h ↦ ?_⟩
    · obtain ⟨_, _⟩ := hA C
      obtain ⟨g, rfl⟩ := b.surjective g
      obtain ⟨p, rfl⟩ := b.surjective p
      rw [← map_mul, hb, hb, hb, hmul]
      exact h2 g ((baseChangePointsMulEquiv_mem_parabolic_iff l p).mp hp)
    · obtain ⟨_, _⟩ := hA C
      obtain ⟨g, rfl⟩ := b.surjective g
      rw [← baseChangePointsMulEquiv_pointsHom, ← map_mul, hb, hb, hb, hmul]
      exact h3 s g
    · obtain ⟨_, _⟩ := hA k
      obtain ⟨u, rfl⟩ := b.surjective u
      rw [BialgHom.oppositeCocharacter_baseChangeCocharacter] at hu
      refine (congrArg b (h4 ((baseChangePointsMulEquiv_mem_unipotent_iff _ u).mp hu)
        fun x ↦ ?_)).trans (map_one b)
      have := h (b x)
      rw [← map_mul, hb, hb] at this
      exact (IsUnit.of_mul_eq_one _ hcC).mul_left_cancel this

/-- An identity `e h(x y) = h(x) h(y)` between points with values in an `A`-algebra `T` that holds
over `K ⊗ T` holds at the images of the points in every `T`-algebra in which a suitable nonzero
element of `A` is invertible. -/
private theorem exists_ne_zero_forall_mapValue_mul (K : Type u) [Field K]
    [Algebra A K] [IsFractionRing A K] {T : Type u} [CommRing T] [Algebra A T] (e : A) (h : H)
    (x y : WithConv (H →ₐ[A] T))
    (hK : let ι : T →ₐ[A] K ⊗[A] T := Algebra.TensorProduct.includeRight
      algebraMap A _ e * (AlgHom.mapValue ι x * AlgHom.mapValue ι y).ofConv h =
        (AlgHom.mapValue ι x).ofConv h * (AlgHom.mapValue ι y).ofConv h) :
    ∃ a : A, a ≠ 0 ∧ ∀ {C : Type u} [CommRing C] [Algebra A C], IsUnit (algebraMap A C a) →
      ∀ φ : T →ₐ[A] C, algebraMap A C e * (AlgHom.mapValue φ x * AlgHom.mapValue φ y).ofConv h =
        (AlgHom.mapValue φ x).ofConv h * (AlgHom.mapValue φ y).ofConv h := by
  have key {C : Type u} [CommRing C] [Algebra A C] (φ : T →ₐ[A] C) :
      φ (algebraMap A T e * (x * y).ofConv h - x.ofConv h * y.ofConv h) = 0 ↔
        algebraMap A C e * (AlgHom.mapValue φ x * AlgHom.mapValue φ y).ofConv h =
          (AlgHom.mapValue φ x).ofConv h * (AlgHom.mapValue φ y).ofConv h := by
    rw [← map_mul (AlgHom.mapValue φ)]
    simp [sub_eq_zero]
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A)
    (TensorProduct.mk A K T 1)).mp ((key _).mpr hK)
  refine ⟨a, nonZeroDivisors.ne_zero a.property, fun hC φ ↦
    (key φ).mp (hC.mul_right_eq_zero.mp ?_)⟩
  rw [← Algebra.smul_def, ← map_smul]
  exact (congrArg φ ha).trans (map_zero φ)

/-- The transformation rule of a semi-invariant under `P(λ)` spreads out: it is an identity at the
universal pair of points. -/
private theorem exists_ne_zero_forall_mul_mem_parabolic (K : Type u) [Field K]
    [Algebra A K] [IsFractionRing A K] (e : A) (h : H)
    (hK : ∀ {C : Type u} [CommRing C] [Algebra A C] [Algebra K C] [IsScalarTower A K C]
      (g : WithConv (H →ₐ[A] C)) {p : WithConv (H →ₐ[A] C)}, p ∈ parabolic C l →
        algebraMap A C e * (g * p).ofConv h = g.ofConv h * p.ofConv h) :
    ∃ a : A, a ≠ 0 ∧ ∀ {C : Type u} [CommRing C] [Algebra A C], IsUnit (algebraMap A C a) →
      ∀ (g : WithConv (H →ₐ[A] C)) {p : WithConv (H →ₐ[A] C)}, p ∈ parabolic C l →
        algebraMap A C e * (g * p).ofConv h = g.ofConv h * p.ofConv h := by
  let I := (parabolicDefiningHopfIdeal l).toIdeal
  let p : WithConv (H →ₐ[A] H ⊗[A] (H ⧸ I)) :=
    toConv (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ A I))
  have hp : p ∈ parabolic _ l := toConv_comp_mkₐ_mem_parabolic l _
  obtain ⟨a, ha, h₁⟩ := exists_ne_zero_forall_mapValue_mul K e h
    (toConv Algebra.TensorProduct.includeLeft) p (hK _ (parabolic_le_comap _ hp))
  refine ⟨a, ha, fun {C} _ _ hC g' p' hp' ↦ ?_⟩
  let φ : H ⊗[A] (H ⧸ I) →ₐ[A] C := Algebra.TensorProduct.lift g'.ofConv
    (Ideal.Quotient.liftₐ I p'.ofConv fun _ hx ↦ (l.mem_parabolic_iff_toIdeal_le_ker p').mp hp' hx)
    fun _ _ ↦ .all _ _
  have hg : φ.comp Algebra.TensorProduct.includeLeft = g'.ofConv := AlgHom.ext fun x ↦ by simp [φ]
  have hp : φ.comp (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ A I)) =
      p'.ofConv := AlgHom.ext fun x ↦ by
    simpa [φ] using DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I p'.ofConv _) x
  simpa only [p, AlgHom.mapValue_apply, ofConv_toConv, hg, hp, toConv_ofConv] using h₁ hC φ

/-- The transformation rule of a semi-invariant under left translation by `λ` spreads out: it is an
identity at the universal point of `𝔾ₘ × G`. -/
private theorem exists_ne_zero_forall_pointsHom_mul (K : Type u) [Field K]
    [Algebra A K] [IsFractionRing A K] (e : A) (h : H)
    (hK : ∀ {C : Type u} [CommRing C] [Algebra A C] [Algebra K C] [IsScalarTower A K C] (s : Cˣ)
      (g : WithConv (H →ₐ[A] C)),
        algebraMap A C e * (pointsHom C l s * g).ofConv h =
          (pointsHom C l s).ofConv h * g.ofConv h) :
    ∃ a : A, a ≠ 0 ∧ ∀ {C : Type u} [CommRing C] [Algebra A C], IsUnit (algebraMap A C a) →
      ∀ (s : Cˣ) (g : WithConv (H →ₐ[A] C)),
        algebraMap A C e * (pointsHom C l s * g).ofConv h =
          (pointsHom C l s).ofConv h * g.ofConv h := by
  let s : (LaurentPolynomial A ⊗[A] H)ˣ :=
    Units.map (Algebra.TensorProduct.includeLeft :
      LaurentPolynomial A →ₐ[A] LaurentPolynomial A ⊗[A] H).toMonoidHom
        (LaurentPolynomial.genericUnit A)
  obtain ⟨a, ha, h₁⟩ := exists_ne_zero_forall_mapValue_mul K e h (pointsHom _ l s)
    (toConv Algebra.TensorProduct.includeRight) (by
      intro ι
      rw [mapValue_pointsHom]
      exact hK _ _)
  refine ⟨a, ha, fun {C} _ _ hC s' g' ↦ ?_⟩
  let φ : LaurentPolynomial A ⊗[A] H →ₐ[A] C :=
    Algebra.TensorProduct.lift (laurentEval s') g'.ofConv fun _ _ ↦ .all _ _
  have hg : φ.comp Algebra.TensorProduct.includeRight = g'.ofConv := AlgHom.ext fun x ↦ by simp [φ]
  have hs : Units.map φ.toMonoidHom s = s' := by
    ext
    simp [φ, s]
  have := h₁ hC φ
  rwa [mapValue_pointsHom, hs, AlgHom.mapValue_apply, ofConv_toConv, hg, toConv_ofConv] at this

/-- **Separating semi-invariants spread out.** Let `G` be an affine group of finite type over a
domain `A` with fraction field `K`, and let `λ` be a cocharacter of `G`. If `λ` has a separating
parabolic semi-invariant function on the generic fibre `G_K`, then for some nonzero `a : A` it has
one on `G_B` for every `A`-algebra `B` in which `a` is a unit, for instance for `B = A[1/a]`. -/
theorem IsSeparatingParabolicSemiInvariant.exists_ne_zero_forall_baseChange
    [Algebra.FiniteType A H] {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]
    {f : K ⊗[A] H} (hf : IsSeparatingParabolicSemiInvariant (l.baseChangeCocharacter K) f) :
    ∃ a : A, a ≠ 0 ∧ ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      ∃ g : B ⊗[A] H, IsSeparatingParabolicSemiInvariant (l.baseChangeCocharacter B) g := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain
  -- Write `f = c ⊗ h`. Then `c⁻¹ = h(1)`.
  obtain ⟨c, h, rfl⟩ : ∃ (c : K) (h : H), c ⊗ₜ h = f := by
    obtain ⟨⟨h, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors A) (TensorProduct.mk A K H 1) f
    refine ⟨(algebraMap A K s)⁻¹, h, ?_⟩
    have hs0 : algebraMap A K s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property
    rw [← mul_one (algebraMap A K s)⁻¹, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      inv_smul_eq_iff₀ hs0, algebraMap_smul]
    exact hs.symm
  have hc : c * algebraMap A K (Coalgebra.counit h) = 1 := by
    simpa [Algebra.smul_def, mul_comm] using hf.counit_eq_one
  obtain ⟨h₁, h₂, h₃⟩ := (isSeparatingParabolicSemiInvariant_tmul_iff hc).mp hf
  have h0 : (Coalgebra.counit h : A) ≠ 0 := fun h0 ↦ by simp [h0] at hc
  obtain ⟨a₁, ha₁, H₁⟩ := exists_ne_zero_forall_mul_mem_parabolic K _ h h₁
  obtain ⟨a₂, ha₂, H₂⟩ := exists_ne_zero_forall_pointsHom_mul K _ h h₂
  have hU {k : Type u} [Field k] [Algebra A k] (u : WithConv (H →ₐ[A] k)) :
      u ∈ unipotent k l.oppositeCocharacter ↔
        l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal ≤
          RingHom.ker (u.ofConv : H →+* k) :=
    BialgHom.mem_unipotent_iff_toIdeal_le_ker _ u
  have : FaithfulSMul A (AlgebraicClosure K) := .trans A K _
  obtain ⟨a₃, ha₃, H₃⟩ := exists_ne_zero_forall_eq_one_of_forall_apply_mul_eq.{u, u, u, u}
    (AlgebraicClosure K) _ h fun u hu ↦ h₃ ((hU u).mpr hu)
  refine ⟨Coalgebra.counit h * (a₁ * (a₂ * a₃)), by simp [h0, ha₁, ha₂, ha₃], fun B _ _ hB ↦ ?_⟩
  simp only [map_mul, IsUnit.mul_iff] at hB
  obtain ⟨hB0, hB1, hB2, hB3⟩ := hB
  have hC {C : Type u} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] {a : A}
      (ha : IsUnit (algebraMap A B a)) : IsUnit (algebraMap A C a) := by
    rw [IsScalarTower.algebraMap_apply A B C]
    exact ha.map _
  obtain ⟨c', hc'⟩ := hB0.exists_left_inv
  exact ⟨c' ⊗ₜ h, (isSeparatingParabolicSemiInvariant_tmul_iff hc').mpr
    ⟨H₁ (hC hB1), H₂ (hC hB2), fun hu ↦ H₃ (hC hB3).ne_zero _ ((hU _).mp hu)⟩⟩

end Cocharacter
end TauCeti
