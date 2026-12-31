/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.Henselian.SmoothSection
import TauCeti.RingTheory.Valuation.ValuationRing.Polynomial

/-!
# An integrality criterion for points of the opposite unipotent subgroup

Let `V` be a valuation ring with algebraically closed fraction field `L`, let `λ` be a cocharacter
of a smooth affine group `G`, and let `f` be a parabolic semi-invariant function for `λ`. If
`u ∈ U(-λ)(L)` is such that `f(x u) ∈ V` for all `x ∈ G(V)`, then `u ∈ G(V)`
(`TauCeti.Cocharacter.IsParabolicSemiInvariant.exists_mapValue_eq`).

For the proof consider the family `u(a) = λ(a)⁻¹ u λ(a)`, which extends to `a = 0` with `u(0) = 1`.
If `u` is not integral, let `t` be the scalar with largest valuation such that the family
`e(s) = u(t s)` is integral. It is in the maximal ideal, and the reduction of `e` over the residue
field `κ` of `V` is not constant, because some coefficient of `e` of positive degree is `1`. On the
other hand, `f(x u(a))` is a polynomial in `a` for `x ∈ G(V)`; its values at the units of `V` are
integral by hypothesis, so its coefficients are integral. Hence `f(x e(s)) = f(x u(t s))` is
congruent to `f(x)` modulo the maximal ideal, for all `x`. As `G(V) → G(κ)` is surjective, the
reduction of `e(s)` fixes the reduction of `f`, so it is `1`. This is a contradiction.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4,
  for the Iwasawa decomposition, to which this criterion is applied.
-/

public section

open Polynomial WithConv TauCeti TauCeti.Cocharacter IsLocalRing

universe u

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {V L : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Field L]
  [Algebra V L] [IsFractionRing V L] [Algebra R V] [Algebra R L] [IsScalarTower R V L]

/-- **Scaling a family of points.** Let `E` be an `L[X]`-valued point, for `L` algebraically closed,
such that `E(0)` is integral and `E(1)` is not. There is a nonzero `t` in the maximal ideal of `V`
such that `E(t X)` is a `V[X]`-valued point `F` with a coefficient of positive degree equal to `1`.
-/
private theorem exists_extend_scale [IsAlgClosed L] [Algebra.FiniteType R H]
    (E : H →ₐ[R] L[X]) (hE : ∀ h, (E h).coeff 0 ∈ Set.range (algebraMap V L))
    (hE' : ∃ h, (E h).eval 1 ∉ Set.range (algebraMap V L)) :
    ∃ t ∈ maximalIdeal V, t ≠ 0 ∧ ∃ F : H →ₐ[R] V[X],
      (∀ h n, algebraMap V L ((F h).coeff n) = (E h).coeff n * algebraMap V L t ^ n) ∧
      ∃ h, ∃ n > 0, (F h).coeff n = 1 := by
  classical
  let ψ : V[X] →ₐ[R] L[X] := mapAlgHom (IsScalarTower.toAlgHom R V L)
  have hψ : Function.Injective ψ := map_injective _ (FaithfulSMul.algebraMap_injective V L)
  have hψr (p : L[X]) : p ∈ Set.range ψ ↔ ∀ n, p.coeff n ∈ Set.range (algebraMap V L) :=
    lifts_iff_coeff_lifts (f := algebraMap V L) p
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := H)
  -- Integrality can be tested on the coefficients of finitely many generators.
  have hlift (E' : H →ₐ[R] L[X])
      (h' : ∀ h ∈ S, ∀ n, (E' h).coeff n ∈ Set.range (algebraMap V L)) :
      ∃ F : H →ₐ[R] V[X], ψ.comp F = E' := by
    refine (AlgHom.range_comp_left_eq_of_adjoin_eq_top (A := H) (a := ((↑) : S → H)) ψ hψ
      (by simpa using hS)).ge fun i ↦ (hψr _).mpr (h' i i.property)
  let I := (S.biUnion fun h ↦ (E h).support.image (h, ·)).filter fun i ↦ 0 < i.2
  have hI {h : H} (hh : h ∈ S) {n : ℕ} (hn : 0 < n) (h0 : (E h).coeff n ≠ 0) : (h, n) ∈ I := by
    simp [I, hh, hn, h0]
  obtain ⟨t, ht, ht0, htI, i, hi, hi1⟩ :=
    ValuationRing.exists_forall_mul_pow_mem_range (V := V) I (fun i ↦ (E i.1).coeff i.2) Prod.snd
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) <| by
    by_contra! hcon
    obtain ⟨F, hF⟩ := hlift E fun h hh n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hE h
      · by_cases h0 : (E h).coeff n = 0
        · exact ⟨0, by rw [h0, map_zero]⟩
        · exact hcon _ (hI hh hn h0)
    obtain ⟨h, hh⟩ := hE'
    refine hh ⟨(F h).eval 1, ?_⟩
    rw [← hF]
    simp [ψ, aeval_def]
  obtain ⟨F, hF⟩ := hlift (((aeval (C (algebraMap V L t) * X)).restrictScalars R).comp E)
    fun h hh n ↦ by
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← comp_eq_aeval,
        comp_C_mul_X_coeff]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hE h
      · by_cases h0 : (E h).coeff n = 0
        · exact ⟨0, by rw [h0, map_zero, zero_mul]⟩
        · exact htI _ (hI hh hn h0)
  have hFc (h : H) (n : ℕ) :
      algebraMap V L ((F h).coeff n) = (E h).coeff n * algebraMap V L t ^ n := by
    have := congrArg (fun p : L[X] ↦ p.coeff n) (AlgHom.congr_fun hF h)
    simpa [ψ, ← comp_eq_aeval, comp_C_mul_X_coeff] using this
  refine ⟨t, ht, ht0, F, hFc, i.1, i.2, (Finset.mem_filter.mp hi).2, ?_⟩
  exact FaithfulSMul.algebraMap_injective V L (by rw [hFc, hi1, map_one])

/-- Under the hypothesis of `IsParabolicSemiInvariant.exists_mapValue_eq`, the function
`a ↦ f(x u(a))` for the family `u(a) = λ(a)⁻¹ u λ(a)`, with `u(0) = 1`, is a polynomial with
coefficients in `V`. -/
private theorem IsParabolicSemiInvariant.exists_polynomial [Infinite (ResidueField V)]
    {l : H →ₐc[R] LaurentPolynomial R} {f : H} (hf : IsParabolicSemiInvariant l f)
    {u : WithConv (H →ₐ[R] L)} (hu : u ∈ unipotent L l.oppositeCocharacter)
    (h : ∀ x : WithConv (H →ₐ[R] V),
      (AlgHom.mapValue (IsScalarTower.toAlgHom R V L) x * u).ofConv f ∈
        Set.range (algebraMap V L)) (x : WithConv (H →ₐ[R] V)) :
    ∃ Q : V[X], Q.eval 0 = x.ofConv f ∧ ∀ a : V, algebraMap V L (Q.eval a) =
      (AlgHom.mapValue (IsScalarTower.toAlgHom R V L) x *
        AlgHom.mapValue ((aeval (algebraMap V L a)).restrictScalars R)
          (extend L l.oppositeCocharacter ⟨u, unipotent_le_parabolic hu⟩)).ofConv f := by
  let ι : V →ₐ[R] L := IsScalarTower.toAlgHom R V L
  let P : parabolic L l.oppositeCocharacter := ⟨u, unipotent_le_parabolic hu⟩
  let E := extend L l.oppositeCocharacter P
  let q : L[X] := (AlgHom.mapValue (IsScalarTower.toAlgHom R L L[X])
    (AlgHom.mapValue ι x) * E).ofConv f
  have hq (a : L) : q.eval a = (AlgHom.mapValue ι x *
      AlgHom.mapValue ((aeval a).restrictScalars R) E).ofConv f := by
    have : AlgHom.mapValue ((aeval a).restrictScalars R)
        (AlgHom.mapValue (IsScalarTower.toAlgHom R L L[X]) (AlgHom.mapValue ι x)) =
          AlgHom.mapValue ι x := by
      ext; simp
    conv_rhs => rw [← this, ← map_mul]
    simp [q]
  -- It suffices that the value of `q` at a certain unit `c` is integral.
  obtain ⟨c, hc⟩ := ValuationRing.exists_unit_mem_lifts_of_eval_mem_range (V := V) q
  obtain ⟨Q, hQ⟩ : ∃ Q : V[X], Q.map (algebraMap V L) = q := (mem_lifts q).mp <| hc <| by
    have h1 := toConv_aeval_unit_comp_extend P (Units.map (algebraMap V L).toMonoidHom c)
    have h2 : pointsHom L l.oppositeCocharacter (Units.map (algebraMap V L).toMonoidHom c) =
        AlgHom.mapValue ι (pointsHom V l.oppositeCocharacter c) := by
      rw [mapValue_pointsHom]; rfl
    have hP : (pointsHom V l.oppositeCocharacter c)⁻¹ ∈ parabolic V l := by
      rw [pointsHom_oppositeCocharacter, map_inv, inv_inv]
      exact levi_le_parabolic (pointsHom_mem_levi c)
    rw [← AlgHom.mapValue_apply] at h1
    rw [hq, show algebraMap V L c = (Units.map (algebraMap V L).toMonoidHom c : L) from rfl, h1,
      h2, ← mul_assoc, ← mul_assoc, ← map_inv, ← map_mul,
      hf.apply_mul_of_mem_parabolic _ (parabolic_le_comap ι hP)]
    obtain ⟨y, hy⟩ := h (x * pointsHom V l.oppositeCocharacter c)
    refine ⟨y * (pointsHom V l.oppositeCocharacter c)⁻¹.ofConv f, ?_⟩
    rw [map_mul, hy, AlgHom.mapValue_apply ι (pointsHom V l.oppositeCocharacter c)⁻¹]
    rfl
  have hQa (a : V) : algebraMap V L (Q.eval a) = (AlgHom.mapValue ι x *
      AlgHom.mapValue ((aeval (algebraMap V L a)).restrictScalars R) E).ofConv f := by
    rw [← eval_map_apply, hQ, hq]
  refine ⟨Q, FaithfulSMul.algebraMap_injective V L ?_, hQa⟩
  have h1 : AlgHom.mapValue ((aeval (0 : L)).restrictScalars R) E = 1 := by
    ext h
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero, coeff_zero_extend_of_mem_unipotent hu,
      AlgHom.convOne_apply]
  rw [hQa, map_zero, h1, mul_one]
  simp [ι]

/-- If `u ∈ U(λ)(L)` is not a point over `V`, there are `t` in the maximal ideal of `V` and a
`V[X]`-valued point `F` with `F(s) = λ(t s) u λ(t s)⁻¹`, such that `F` has a coefficient of positive
degree equal to `1`. -/
private theorem exists_scaled_family [IsAlgClosed L] [Algebra.FiniteType R H]
    {l : H →ₐc[R] LaurentPolynomial R} {u : WithConv (H →ₐ[R] L)} (hu : u ∈ unipotent L l)
    (hcon : ¬ ∃ v : WithConv (H →ₐ[R] V),
      AlgHom.mapValue (IsScalarTower.toAlgHom R V L) v = u) :
    ∃ t ∈ maximalIdeal V, ∃ F : H →ₐ[R] V[X],
      (∀ s : V, AlgHom.mapValue (IsScalarTower.toAlgHom R V L)
          (toConv (((aeval s).restrictScalars R).comp F)) =
        AlgHom.mapValue ((aeval (algebraMap V L (t * s))).restrictScalars R)
          (extend L l ⟨u, unipotent_le_parabolic hu⟩)) ∧
      (∀ s : Vˣ, toConv (((aeval (s : V)).restrictScalars R).comp F) ∈ unipotent V l) ∧
      ∃ h, ∃ n > 0, (F h).coeff n = 1 := by
  let ι : V →ₐ[R] L := IsScalarTower.toAlgHom R V L
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective V L
  let P : parabolic L l := ⟨u, unipotent_le_parabolic hu⟩
  have hE1 (h : H) : ((extend L l P).ofConv h).eval 1 = u.ofConv h := by
    simpa using congrArg (fun x : WithConv (H →ₐ[R] L) ↦ x.ofConv h)
      (toConv_aeval_one_comp_extend P)
  obtain ⟨t, ht, ht0, F, hF, h1⟩ := exists_extend_scale (V := V) (extend L l P).ofConv
    (fun h ↦ ⟨algebraMap R V (Coalgebra.counit h), by
      rw [coeff_zero_extend_of_mem_unipotent hu, IsScalarTower.algebraMap_apply R V L]⟩) <| by
    by_contra! hc
    obtain ⟨v, hv⟩ := (AlgHom.range_comp_left_of_injective (A := H) ι hι).ge
      (show u.ofConv ∈ _ from fun h ↦ by
        obtain ⟨y, hy⟩ := hc h
        exact ⟨y, hy.trans (hE1 h)⟩)
    exact hcon ⟨toConv v, by rw [AlgHom.mapValue_apply]; exact congrArg toConv hv⟩
  have he (s : V) : AlgHom.mapValue ι (toConv (((aeval s).restrictScalars R).comp F)) =
      AlgHom.mapValue ((aeval (algebraMap V L (t * s))).restrictScalars R) (extend L l P) := by
    ext h
    have : (F h).map (algebraMap V L) =
        ((extend L l P).ofConv h).comp (C (algebraMap V L t) * X) := by
      ext n
      rw [coeff_map, hF, comp_C_mul_X_coeff]
    have := congrArg (eval (algebraMap V L s)) this
    rw [eval_map_apply, eval_comp] at this
    simpa [ι] using this
  refine ⟨t, ht, F, he, fun s ↦ ?_, h1⟩
  rw [← mapValue_mem_unipotent_iff hι, he]
  have hs : algebraMap V L (t * s) ≠ 0 := by simpa using ht0
  have := toConv_aeval_unit_comp_extend P (Units.mk0 _ hs)
  rw [Units.val_mk0, ← AlgHom.mapValue_apply] at this
  rw [this]
  exact conj_mem_unipotent (levi_le_parabolic (pointsHom_mem_levi _)) hu

/-- **Integrality criterion.** Let `V` be a valuation ring with algebraically closed fraction field
`L`, and `f` a parabolic semi-invariant function for the cocharacter `λ` of a smooth affine group
`G`. If `u ∈ U(-λ)(L)` satisfies `f(x u) ∈ V` for all `x ∈ G(V)`, then `u` comes from `G(V)`. -/
theorem IsParabolicSemiInvariant.exists_mapValue_eq [IsAlgClosed L] [Algebra.Smooth R H]
    {l : H →ₐc[R] LaurentPolynomial R} {f : H} (hf : IsParabolicSemiInvariant l f)
    {u : WithConv (H →ₐ[R] L)} (hu : u ∈ unipotent L l.oppositeCocharacter)
    (h : ∀ x : WithConv (H →ₐ[R] V),
      (AlgHom.mapValue (IsScalarTower.toAlgHom R V L) x * u).ofConv f ∈
        Set.range (algebraMap V L)) :
    ∃ v : WithConv (H →ₐ[R] V), AlgHom.mapValue (IsScalarTower.toAlgHom R V L) v = u := by
  have : IsAbsolutelyIntegrallyClosed V := .of_isIntegrallyClosed_of_isAlgClosed (K := L)
  have : Infinite (ResidueField V) := IsAlgClosed.instInfinite
  let ι : V →ₐ[R] L := IsScalarTower.toAlgHom R V L
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective V L
  by_contra hcon
  obtain ⟨t, ht, F, he, heu, h₀, n₀, hn₀, h1⟩ := exists_scaled_family hu hcon
  let e (s : V) : WithConv (H →ₐ[R] V) := toConv (((aeval s).restrictScalars R).comp F)
  have key (x : WithConv (H →ₐ[R] V)) (s : V) :
      residue V ((x * e s).ofConv f) = residue V (x.ofConv f) := by
    obtain ⟨Q, hQ0, hQ⟩ := hf.exists_polynomial hu h x
    have hs : Q.eval (t * s) = (x * e s).ofConv f := hι <| by
      refine (hQ _).trans ?_
      rw [← he, ← map_mul]
      simp [e, ι]
    rw [← hs, ← hQ0, ← eval_map_apply, ← eval_map_apply, map_mul, (residue_eq_zero_iff t).mpr ht,
      zero_mul, map_zero]
  have hone (s : Vˣ) : AlgHom.mapValue (IsScalarTower.toAlgHom R V (ResidueField V)) (e s) = 1 := by
    refine hf.eq_one_of_forall_apply_mul_eq (unipotent_le_comap _ (heu s)) fun x ↦ ?_
    obtain ⟨x', hx'⟩ := HenselianLocalRing.comp_surjective_of_smooth_of_algebra (S := V) x.ofConv
    obtain rfl : AlgHom.mapValue (IsScalarTower.toAlgHom R V (ResidueField V)) (toConv x') = x :=
      by rw [AlgHom.mapValue_apply]; exact congrArg toConv hx'
    rw [← map_mul]
    simpa using key (toConv x') s
  -- So the reduction of the scaled family is constant, although it has a nonconstant coefficient.
  have hzero : X * ((F h₀).map (residue V) - C (residue V (algebraMap R V (Coalgebra.counit h₀)))) =
      0 := by
    refine Polynomial.funext fun a ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨s, rfl⟩ := residue_surjective a
    have hs : IsUnit s := (residue_ne_zero_iff_isUnit s).mp ha
    have := congrArg (fun x : WithConv (H →ₐ[R] ResidueField V) ↦ x.ofConv h₀) (hone hs.unit)
    have h2 : residue V ((F h₀).eval s) = residue V (algebraMap R V (Coalgebra.counit h₀)) := by
      simpa [e, IsScalarTower.algebraMap_apply R V (ResidueField V)] using this
    simp [eval_map_apply, h2]
  have := congrArg (fun p ↦ p.coeff n₀) ((mul_eq_zero.mp hzero).resolve_left X_ne_zero)
  simp [h1, coeff_C, hn₀.ne'] at this

end TauCeti.Cocharacter
