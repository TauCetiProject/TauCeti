/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Cocycle
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Reduction
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.SpanSingleton

/-!
# Lifting invariant elements of descent data along a `p`-adic lift

Let `ρ : R ⟶ R'` be a morphism of presheaves of commutative rings such that every `R(Y)` is
`p`-adically complete with reduction `R'(Y) = R(Y) / p`, and such that `R` is a flat lift in the
following weak sense: for each `k`, either `p ^ k = 0` in all `R(Y)`, or every element killed by
`p ^ k` is a multiple of `p`. We say that `ρ` is a `p`-adic lift (`IsPadicLift`). Examples are the
reductions of the rings of Witt vectors, and of truncated Witt vectors, of perfect rings of
characteristic `p`.

Let `D` be a descent datum of finite projective modules over `R` along a family `f`, and suppose
that a module `N` descends its reduction to `R'`. An element of `N` gives an invariant family of
elements of the reductions of the `D i`. This file lifts it to an invariant family of elements of
the `D i`, if additive cocycles with values in `R'` are coboundaries. The lift is constructed modulo
`p ^ k` by induction on `k`: the failure of invariance of a lift modulo `p ^ k` is an additive
cocycle with values in `N`, and if it is the coboundary of `z`, then a correction of the lift by
`p ^ k z` is invariant modulo `p ^ (k + 1)`.

## Main definitions

* `TauCeti.finiteProjectiveOver.IsPadicLift`: the condition on `ρ`.
* `TauCeti.finiteProjectiveOver.IsInvariant`: a family of elements `x i` of the modules `D i` which
  is compatible with the transition morphisms of `D`.

## Main statements

* `TauCeti.finiteProjectiveOver.IsPadicLift.exists_isInvariant`: invariant elements lift.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), where descent for Witt vectors of length `n` is reduced to length
  one.
-/

public section

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.DescentData (mapObjHom)

universe u v w t

namespace TauCeti.finiteProjectiveOver

section Adic

variable (A : Type*) {M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {p : ℕ}

private theorem exists_forall_eq_add_pow_nsmul [IsPrecomplete (Ideal.span {(p : A)}) M]
    {x : ℕ → M} (h : ∀ k, ∃ z, x (k + 1) = x k + p ^ (k + 1) • z) :
    ∃ L, ∀ k, ∃ z, L = x k + p ^ k • z := by
  simp only [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow] at h ⊢
  refine IsPrecomplete.exists_forall_eq_add_pow_smul fun k ↦ ?_
  obtain ⟨z, hz⟩ := h k
  exact ⟨(p : A) • z, by rw [hz, pow_succ, mul_smul]⟩

private theorem eq_zero_of_forall_exists_eq_pow_nsmul [IsHausdorff (Ideal.span {(p : A)}) M]
    {x : M} (h : ∀ k, ∃ z, x = p ^ k • z) : x = 0 := by
  simp only [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow] at h
  exact IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul h

end Adic

variable {C : Type w} [Category.{v} C]

/-- A morphism `ρ : R ⟶ R'` of presheaves of commutative rings is a *`p`-adic lift* if every `R(Y)`
is `p`-adically complete with reduction `R'(Y) = R(Y) / p`, and if for each `k` either `p ^ k = 0`
in all `R(Y)`, or every element of `R(Y)` killed by `p ^ k` is a multiple of `p`. -/
structure IsPadicLift {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R') (p : ℕ) : Prop where
  surjective (Y : C) : Function.Surjective (ρ.app (op Y)).hom
  dvd (Y : C) (a : R.obj (op Y)) : (ρ.app (op Y)).hom a = 0 → (p : R.obj (op Y)) ∣ a
  natCast_eq_zero (Y : C) : (p : R'.obj (op Y)) = 0
  isAdicComplete (Y : C) : IsAdicComplete (Ideal.span {(p : R.obj (op Y))}) (R.obj (op Y))
  pow_eq_zero_or_dvd (k : ℕ) : (∀ Y : C, (p : R.obj (op Y)) ^ k = 0) ∨
    ∀ (Y : C) (a : R.obj (op Y)), (p : R.obj (op Y)) ^ k * a = 0 → (p : R.obj (op Y)) ∣ a

variable {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} {ρ : R ⟶ R'} {p : ℕ} {ι : Type t} {S : C} {X : ι → C}
  {f : ∀ i, X i ⟶ S}

/-- A family of elements `x i` of the modules of a descent datum `D` is *invariant* if the
transition morphisms of `D` send the restriction of `x i` to the restriction of `x j`. -/
-- The body is exposed so that invariance can be used as an equation between elements.
@[expose]
def IsInvariant (D : (finiteProjectiveOver R).DescentData f) (x : ∀ i, carrier (D.obj i)) : Prop :=
  ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
    (hv : v ≫ f j = q), linearMap (D.hom q u v hu hv) (oneTmul u _ (x i)) = oneTmul v _ (x j)

/-- Invariance of a family of elements modulo `p ^ k`. -/
private def IsInvariantMod (D : (finiteProjectiveOver R).DescentData f) (p k : ℕ)
    (x : ∀ i, carrier (D.obj i)) : Prop :=
  ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
    (hv : v ≫ f j = q), ∃ a,
      linearMap (D.hom q u v hu hv) (oneTmul u _ (x i)) - oneTmul v _ (x j) = p ^ k • a

variable {D : (finiteProjectiveOver R).DescentData f} {N : Fiber R' S}

theorem IsInvariant.smul {x : ∀ i, carrier (D.obj i)} (hx : IsInvariant D x) (a : R.obj (op S)) :
    IsInvariant D fun i ↦ (R.map (f i).op).hom a • x i := fun Y q i j u v hu hv ↦ by
  rw [(oneTmul u _).map_smulₛₗ, (oneTmul v _).map_smulₛₗ, map_smul, hx q u v hu hv,
    map_map_apply R hu, map_map_apply R hv]

/-- If the elements of the ring `R(Y)` killed by `p ^ k` are multiples of `p`, then the same is
true for elements of the restriction of a finite projective module. -/
private theorem exists_eq_nsmul_of_pow_nsmul_eq_zero {Y Z : C} {k : ℕ}
    (hk : ∀ a : R.obj (op Y), (p : R.obj (op Y)) ^ k * a = 0 → (p : R.obj (op Y)) ∣ a)
    {u : Y ⟶ Z} {M : Fiber R Z} {a : carrier (pullbackObj u M)} (h : p ^ k • a = 0) :
    ∃ c, a = p • c := by
  obtain ⟨n, m, l, -, hl⟩ := exists_dualBasis M
  choose c hc using fun i ↦ hk (functional u (l i) a) (by
    simpa [nsmul_eq_mul] using congrArg (functional u (l i)) h)
  refine ⟨∑ i, c i • oneTmul u M (m i), ?_⟩
  simp only [← Nat.cast_smul_eq_nsmul (R.obj (op Y)), Finset.smul_sum, smul_smul, ← hc, hl]

variable (hρ : IsPadicLift ρ p)
  (e : ((finiteProjectiveOver R').toDescentData f).obj N ≅ ((mapRing ρ).mapDescentData f).obj D)

private theorem exists_eq_nsmul_of_toReduction_eq_zero {Y : C}
    (hd : ∀ a, (ρ.app (op Y)).hom a = 0 → (p : R.obj (op Y)) ∣ a) (q : Y ⟶ S) {i : ι}
    (u : Y ⟶ X i) (hu : u ≫ f i = q) {y} (hy : toReduction ρ e q u hu y = 0) : ∃ z, y = p • z := by
  obtain ⟨z, hz⟩ := exists_eq_smul_of_toReduction_eq_zero ρ e hd q u hu hy
  exact ⟨z, hz.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩

private theorem isInvariantMod_one
    (hd : ∀ (Y : C) a, (ρ.app (op Y)).hom a = 0 → (p : R.obj (op Y)) ∣ a)
    {n : carrier N} {x : ∀ i, carrier (D.obj i)}
    (hx : ∀ i, linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ (x i)) = oneTmul (f i) N n) :
    IsInvariantMod D p 1 x := by
  intro Y q i j u v hu hv
  rw [pow_one]
  refine exists_eq_nsmul_of_toReduction_eq_zero e (hd Y) q v hv ?_
  rw [map_sub, toReduction_hom, toReduction_oneTmul, toReduction_oneTmul, hx, hx,
    restrict_oneTmul, restrict_oneTmul, sub_self]

private theorem toReduction_eq_of_pow_nsmul_eq {k : ℕ} {Y : C}
    (hp : (p : R'.obj (op Y)) = 0)
    (hk : ∀ a : R.obj (op Y), (p : R.obj (op Y)) ^ k * a = 0 → (p : R.obj (op Y)) ∣ a)
    (q : Y ⟶ S) {i : ι} (u : Y ⟶ X i) (hu : u ≫ f i = q) {y y'}
    (h : p ^ k • y = p ^ k • y') : toReduction ρ e q u hu y = toReduction ρ e q u hu y' := by
  obtain ⟨c, hc⟩ := exists_eq_nsmul_of_pow_nsmul_eq_zero hk (a := y - y') (by
    rw [nsmul_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, hc, map_nsmul,
    ← Nat.cast_smul_eq_nsmul (R'.obj (op Y)), hp, zero_smul]

/-- If `x` is invariant modulo `p ^ k`, with failure of invariance `p ^ k • a`, then the reduction
of `a` is an additive cocycle with values in the restrictions of `N`, hence a coboundary. -/
private theorem exists_toReduction_eq_sub (hp : ∀ Y, (p : R'.obj (op Y)) = 0)
    (hf : SplitsCocycles R' f) {k : ℕ}
    (hk : ∀ (Y : C) (a : R.obj (op Y)), (p : R.obj (op Y)) ^ k * a = 0 → (p : R.obj (op Y)) ∣ a)
    {x : ∀ i, carrier (D.obj i)}
    {a : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = q → v ≫ f j = q →
      carrier (pullbackObj v (D.obj j))}
    (ha : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q),
      linearMap (D.hom q u v hu hv) (oneTmul u _ (x i)) - oneTmul v _ (x j) =
        p ^ k • a q u v hu hv) :
    ∃ z : ∀ i, carrier (pullbackObj (f i) N), ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i)
      (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q),
      toReduction ρ e q v hv (a q u v hu hv) =
        restrict (f j) v q hv N (z j) - restrict (f i) u q hu N (z i) := by
  refine hf.exists_eq_sub N (fun Y q i j u v hu hv ↦ toReduction ρ e q v hv (a q u v hu hv)) ?_ ?_
  · intro Y Z q i j u v hu hv g
    rw [← toReduction_restrict ρ e q v hv g (g ≫ q) rfl (g ≫ v) rfl (by simp [hv])]
    refine toReduction_eq_of_pow_nsmul_eq e (hp _) (hk _) _ _ _ ?_
    rw [← map_nsmul, ← ha, ← ha, map_sub, restrict_oneTmul,
      ← linearMap_hom_restrict D q u v hu hv g (gq := g ≫ q) rfl rfl (by simp [hu]) (by simp [hv]),
      restrict_oneTmul]
  · intro Y q i j l u v w hu hv hw
    rw [← toReduction_hom ρ e q v w hv hw, ← map_add]
    refine toReduction_eq_of_pow_nsmul_eq e (hp _) (hk _) _ _ _ ?_
    rw [nsmul_add, ← map_nsmul, ← ha, ← ha, ← ha, map_sub, ← linearMap_comp_apply, D.hom_comp]
    abel

include hρ

include e in
private theorem IsPadicLift.exists_isInvariantMod_succ (hf : SplitsCocycles R' f) {k : ℕ}
    {x : ∀ i, carrier (D.obj i)} (hx : IsInvariantMod D p k x) :
    ∃ z : ∀ i, carrier (D.obj i), IsInvariantMod D p (k + 1) fun i ↦ x i + p ^ k • z i := by
  choose a ha using hx
  rcases hρ.pow_eq_zero_or_dvd k with h0 | hk
  · refine ⟨0, fun Y q i j u v hu hv ↦ ⟨0, ?_⟩⟩
    simp only [Pi.zero_apply, nsmul_zero, add_zero]
    rw [ha, ← Nat.cast_smul_eq_nsmul (R.obj (op Y)), Nat.cast_pow, h0, zero_smul]
  obtain ⟨z', hz'⟩ := exists_toReduction_eq_sub e hρ.natCast_eq_zero hf hk ha
  choose z hz using fun i ↦ exists_mapObjHom_reduce_eq ρ e (hρ.surjective (X i)) (z' i)
  refine ⟨z, fun Y q i j u v hu hv ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_nsmul_of_toReduction_eq_zero e (hρ.dvd Y) q v hv
    (y := a q u v hu hv +
      (linearMap (D.hom q u v hu hv) (oneTmul u _ (z i)) - oneTmul v _ (z j))) (by
      rw [map_add, map_sub, toReduction_hom, toReduction_oneTmul, toReduction_oneTmul, hz, hz, hz']
      abel)
  refine ⟨c, ?_⟩
  rw [pow_succ, mul_nsmul', ← hc, nsmul_add, ← ha, nsmul_sub, ← map_nsmul, ← map_nsmul,
    ← map_nsmul, map_add, map_add, map_add]
  abel

/-- **Lifting of invariant elements.** Let `ρ : R ⟶ R'` be a `p`-adic lift such that additive
cocycles along `f` with values in `R'` are coboundaries, and let `N` descend the reduction of the
descent datum `D`. Every element of `N` is the reduction of an invariant family of elements of the
modules `D i`. -/
theorem IsPadicLift.exists_isInvariant (hf : SplitsCocycles R' f) (n : carrier N) :
    ∃ x : ∀ i, carrier (D.obj i), IsInvariant D x ∧
      ∀ i, linearMap (mapObjHom (mapRing ρ) e i) (reduce ρ _ (x i)) = oneTmul (f i) N n := by
  choose x₀ hx₀ using fun i ↦
    exists_mapObjHom_reduce_eq ρ e (hρ.surjective (X i)) (oneTmul (f i) N n)
  choose z hz using fun k (x : {x : ∀ i, carrier (D.obj i) // IsInvariantMod D p (k + 1) x}) ↦
    hρ.exists_isInvariantMod_succ e hf x.property
  let x (k : ℕ) : {x : ∀ i, carrier (D.obj i) // IsInvariantMod D p (k + 1) x} :=
    Nat.rec ⟨x₀, isInvariantMod_one e hρ.dvd hx₀⟩
      (fun k x ↦ ⟨fun i ↦ x.val i + p ^ (k + 1) • z k x i, hz k x⟩) k
  have hx (k i) : (x (k + 1)).val i = (x k).val i + p ^ (k + 1) • z k (x k) i := rfl
  have hc (i) : IsAdicComplete (Ideal.span {(p : R.obj (op (X i)))}) (carrier (D.obj i)) :=
    have := hρ.isAdicComplete (X i)
    .of_finite_projective _ _
  -- The limit `L` of the approximations `x k`.
  choose L hL using fun i ↦ exists_forall_eq_add_pow_nsmul (R.obj (op (X i)))
    (x := fun k ↦ (x k).val i) fun k ↦ ⟨_, hx k i⟩
  refine ⟨L, fun Y q i j u v hu hv ↦ ?_, fun i ↦ ?_⟩
  · have : IsAdicComplete (Ideal.span {(p : R.obj (op Y))}) (carrier (pullbackObj v (D.obj j))) :=
      have := hρ.isAdicComplete Y
      .of_finite_projective _ _
    refine sub_eq_zero.mp <|
      eq_zero_of_forall_exists_eq_pow_nsmul (p := p) (R.obj (op Y)) fun k ↦ ?_
    obtain ⟨a, ha⟩ := (x k).property q u v hu hv
    obtain ⟨b, hb⟩ := hL i k
    obtain ⟨c, hc⟩ := hL j k
    refine ⟨p • a + (linearMap (D.hom q u v hu hv) (oneTmul u _ b) - oneTmul v _ c), ?_⟩
    rw [hb, hc, map_add, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, nsmul_add,
      ← mul_nsmul', ← pow_succ, ← ha, nsmul_sub]
    abel
  · obtain ⟨b, hb⟩ := hL i 1
    have h1 : (x 1).val i = (x 0).val i + p ^ 1 • z 0 (x 0) i := hx 0 i
    simp only [hb, h1, pow_one, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (R'.obj (op (X i))) p,
      hρ.natCast_eq_zero, zero_smul, add_zero]
    exact hx₀ i

end TauCeti.finiteProjectiveOver
