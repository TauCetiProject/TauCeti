/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericallyTrivial

/-!
# Nef line-bundle classes

Let `X` be a scheme over a field `k`. A line-bundle class `a` on `X` is *nef* when its
intersection number `(a · C) = deg_k (a|_C)` is nonnegative for every integral closed curve
`C ⊆ X`, singular curves included. This is the positivity notion dual to the cone of curves: the
nef classes are those pairing nonnegatively with every effective curve, and ampleness criteria
such as Kleiman's are stated in terms of it.

When `X` is proper over `k`, every test curve is a proper integral curve, on which the
intersection number is additive. Hence the nef classes form a submonoid of `Pic X`, the nef cone
at the level of the Picard group, closed under positive powers, and nefness of a positive power
`aⁿ` is nefness of `a`. A class is numerically trivial exactly when it and its inverse are both
nef, so the numerically trivial classes are nef, and twisting by a numerically trivial class does
not change nefness: nefness depends only on the numerical class.

On an integral curve, the only integral closed curve is the curve itself, so a class is nef
exactly when its degree is nonnegative. On the projective line this gives that `𝒪(n)` is nef
exactly when `n ≥ 0`; in particular nefness is weaker than numerical triviality. For a finite
field extension `K / k`, a class on a `K`-scheme is nef over `K` exactly when it is nef over `k`.

For a morphism `f : X ⟶ S`, a class `a` on `X` is *relatively nef* (`f`-nef) when for every point
`s` of `S` its pullback to the scheme-theoretic fibre `X_s = X ×_S Spec κ(s)` is nef over the
residue field `κ(s)`. This is the all-points form of relative nefness, in which the relative
ampleness criteria are stated; it needs no hypothesis on `S`. For proper `f` the relatively nef
classes again form a submonoid of `Pic X`, containing `Pic^τ(X/S)` and every class pulled back
from `S`, and relative nefness depends only on the class in `Num(X/S)`. Relative to a structure
morphism `X ⟶ Spec k` it is nefness over `k`.

## Main declarations

* `LineBundleClass.IsNef k x a`: the class `a` on a scheme `X` with structure morphism
  `x : X ⟶ Spec k` has nonnegative degree on every integral closed curve of `X` over `k`;
* `LineBundleClass.NumericallyTrivial.isNef`: numerically trivial classes are nef;
* `LineBundleClass.IsNef.mul` and `LineBundleClass.IsNef.pow`: on a proper `k`-scheme, nef
  classes are closed under products and powers, and `LineBundleClass.isNef_pow_iff` says that
  `aⁿ` is nef for `n ≠ 0` exactly when `a` is;
* `LineBundleClass.nefClasses k x`: for `X` proper over `k`, the submonoid of nef classes, which
  contains `Pic^τ(X/k)` (`LineBundleClass.numericallyTrivialClasses_le_nefClasses`);
* `LineBundleClass.numericallyTrivial_iff_isNef_and_isNef_inv`: a class is numerically trivial
  exactly when it and its inverse are nef;
* `LineBundleClass.isNef_mul_iff_of_numericallyTrivial`: twisting by a numerically trivial class
  preserves and reflects nefness;
* `LineBundleClass.IsNef.pullback_of_isClosedImmersion`: nefness restricts to closed subschemes;
* `LineBundleClass.isNef_iff_eulerDegree_nonneg`: on an integral curve, a class is nef exactly
  when its degree is nonnegative;
* `LineBundleClass.isNef_iff_of_finiteDimensional`: for a finite field extension `K / k`, nefness
  over `k` and over `K` agree;
* `projectiveLine.isNef_picardDegreeEquiv_symm_iff`: on `ℙ¹_k`, the class of `𝒪(n)` is nef
  exactly when `n ≥ 0`;
* `LineBundleClass.IsRelNef f a`: relative nefness, tested on the scheme-theoretic fibres of `f`;
* `LineBundleClass.relNefClasses f`: for proper `f`, the submonoid of relatively nef classes,
  which contains `Pic^τ(X/S)` (`LineBundleClass.relNumericallyTrivialClasses_le_relNefClasses`)
  and every pullback from the base (`LineBundleClass.isRelNef_pullback`);
* `LineBundleClass.relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv`: a class is relatively
  numerically trivial exactly when it and its inverse are relatively nef;
* `LineBundleClass.isRelNef_mul_iff_of_relNumericallyTrivial`: twisting by a relatively
  numerically trivial class preserves and reflects relative nefness;
* `LineBundleClass.isRelNef_iff_isNef`: relative to a structure morphism `x : X ⟶ Spec k`,
  relative nefness is nefness over `k`.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Definition 1.4.1 and Example 1.4.3.
* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), Section 2.5.
* J. Witaszek, *Keel's base point free theorem and quotients in mixed characteristic*, Ann. of
  Math. 195 (2022), Section 2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace LineBundleClass

section Absolute

variable (k : Type u) [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (.of k))

/-- A line-bundle class `a` on a scheme `X` with structure morphism `x : X ⟶ Spec k` is **nef**
when its intersection number over `k` with every integral closed curve `C ⊆ X` is nonnegative.
The curve is a `k`-scheme through its closed immersion `i : C ⟶ X`, and singular curves are
included. -/
def IsNef (a : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
    C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 → 0 ≤ intersectionNumber k i a

/-- Nefness unfolded: nonnegativity of the intersection number with every integral closed curve
over `k`. -/
theorem isNef_iff (a : LineBundleClass X) :
    IsNef k x a ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X)
      [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 →
        0 ≤ intersectionNumber k i a :=
  Iff.rfl

variable {k x}

/-- The intersection number of a nef class with an integral closed curve over `k` is
nonnegative. -/
theorem IsNef.intersectionNumber_nonneg {a : LineBundleClass X} (ha : IsNef k x a)
    {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1) :
    0 ≤ intersectionNumber k i a :=
  ha C i hi hC

/-- A numerically trivial class is nef: its intersection number with every integral closed curve
is zero. -/
theorem NumericallyTrivial.isNef {a : LineBundleClass X} (ha : NumericallyTrivial k x a) :
    IsNef k x a :=
  fun _ _ _ i _ hi hC ↦ (ha.intersectionNumber_eq_zero i hi hC).ge

variable (k x) in
/-- The trivial class is nef. -/
@[simp]
theorem isNef_one : IsNef k x (1 : LineBundleClass X) :=
  (numericallyTrivial_one k x).isNef

section Proper

variable [IsProper x] {a b : LineBundleClass X}

/-- On a proper `k`-scheme, a product of nef classes is nef. -/
theorem IsNef.mul (ha : IsNef k x a) (hb : IsNef k x b) : IsNef k x (a * b) :=
  fun _ _ _ i _ hi hC ↦ by
    rw [intersectionNumber_mul_of_isClosedImmersion k i hi hC]
    exact add_nonneg (ha.intersectionNumber_nonneg i hi hC) (hb.intersectionNumber_nonneg i hi hC)

/-- On a proper `k`-scheme, every power of a nef class is nef. -/
theorem IsNef.pow (ha : IsNef k x a) (n : ℕ) : IsNef k x (a ^ n) :=
  fun _ _ _ i _ hi hC ↦ by
    rw [intersectionNumber_pow_of_isClosedImmersion k i hi hC]
    exact mul_nonneg (Int.natCast_nonneg n) (ha.intersectionNumber_nonneg i hi hC)

/-- On a proper `k`-scheme, a positive power `aⁿ` of a class is nef exactly when `a` is: the
intersection numbers of `aⁿ` are `n` times those of `a`. -/
@[simp]
theorem isNef_pow_iff {n : ℕ} (hn : n ≠ 0) : IsNef k x (a ^ n) ↔ IsNef k x a := by
  refine ⟨fun ha C _ _ i _ hi hC ↦ ?_, fun ha ↦ ha.pow n⟩
  have h := ha.intersectionNumber_nonneg i hi hC
  rw [intersectionNumber_pow_of_isClosedImmersion k i hi hC] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- On a proper `k`-scheme, a class is numerically trivial exactly when it and its inverse are
both nef. -/
theorem numericallyTrivial_iff_isNef_and_isNef_inv :
    NumericallyTrivial k x a ↔ IsNef k x a ∧ IsNef k x a⁻¹ := by
  refine ⟨fun ha ↦ ⟨ha.isNef, ha.inv.isNef⟩, fun ⟨ha, ha'⟩ ↦
    (numericallyTrivial_iff k x a).mpr fun C _ _ i _ hi hC ↦ ?_⟩
  have h := ha'.intersectionNumber_nonneg i hi hC
  rw [intersectionNumber_inv_of_isClosedImmersion k i hi hC] at h
  exact le_antisymm (neg_nonneg.mp h) (ha.intersectionNumber_nonneg i hi hC)

/-- On a proper `k`-scheme, nefness depends only on the numerical class: twisting by a
numerically trivial class `b` preserves and reflects nefness. -/
theorem isNef_mul_iff_of_numericallyTrivial (hb : NumericallyTrivial k x b) :
    IsNef k x (a * b) ↔ IsNef k x a :=
  ⟨fun h ↦ by simpa using h.mul hb.inv.isNef, fun ha ↦ ha.mul hb.isNef⟩

variable (k x) in
/-- The submonoid of nef classes on a proper `k`-scheme `X`: the nef cone at the level of the
Picard group. -/
def nefClasses : Submonoid (LineBundleClass X) where
  carrier := {a | IsNef k x a}
  mul_mem' := IsNef.mul
  one_mem' := isNef_one k x

/-- Membership in the submonoid of nef classes is nefness. -/
@[simp]
theorem mem_nefClasses : a ∈ nefClasses k x ↔ IsNef k x a :=
  Iff.rfl

variable (k x) in
/-- The numerically trivial classes `Pic^τ(X/k)` are nef. -/
theorem numericallyTrivialClasses_le_nefClasses :
    (numericallyTrivialClasses k x).toSubmonoid ≤ nefClasses k x :=
  fun _ ha ↦ (mem_numericallyTrivialClasses.mp ha).isNef

end Proper

/-- Nefness restricts to closed subschemes: if `a` is nef on `X` and `j : Z ⟶ X` is a closed
immersion, then `j^* a` is nef on `Z`. -/
theorem IsNef.pullback_of_isClosedImmersion {Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
    {a : LineBundleClass X} (ha : IsNef k x a) : IsNef k (j ≫ x) (pullback j a) :=
  fun C _ _ i _ hi hC ↦ by
    rw [intersectionNumber_pullback]
    exact ha.intersectionNumber_nonneg (i ≫ j) (hi.trans (Category.assoc _ _ _).symm) hC

/-- Nefness is invariant under isomorphisms: for an isomorphism `g : Y ⟶ X`, the class `g^* a` is
nef over `k` exactly when `a` is. -/
theorem isNef_pullback_iff_of_isIso {Y : Scheme.{u}} (g : Y ⟶ X) [IsIso g]
    {a : LineBundleClass X} : IsNef k (g ≫ x) (pullback g a) ↔ IsNef k x a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback_of_isClosedImmersion g⟩
  simpa [pullback_comp, pullback_id] using h.pullback_of_isClosedImmersion (inv g)

/-- **Nefness on a curve.** On an integral `k`-scheme of dimension one, a class is nef exactly
when its degree is nonnegative: the scheme is its only integral closed curve. -/
theorem isNef_iff_eulerDegree_nonneg [X.Over (Spec (.of k))] [IsIntegral X]
    (hX : topologicalKrullDim X = 1) {a : LineBundleClass X} :
    IsNef k (X ↘ Spec (.of k)) a ↔ 0 ≤ eulerDegree k a := by
  refine ⟨fun ha ↦ ?_, fun ha C _ _ i _ hi hC ↦ ?_⟩
  · simpa [intersectionNumber_def] using
      ha.intersectionNumber_nonneg (𝟙 X) (Category.id_comp _).symm hX
  · rwa [intersectionNumber_eq_eulerDegree_of_isClosedImmersion k i hX.le hi hC]

end Absolute

section RestrictScalars

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
  {x : X ⟶ Spec (.of K)} {a : LineBundleClass X}

/-- **Restriction of scalars.** Let `K / k` be a field extension and `x : X ⟶ Spec K`. A class nef
over `K` is nef over `k`, for `X` regarded as a `k`-scheme through `Spec K ⟶ Spec k`: an integral
closed curve of `X` over `k` lies over `K` through `X`, and its degree over `k` is `[K : k]` times
its degree over `K`. -/
theorem IsNef.restrictScalars (h : IsNef K x a) :
    IsNef k (x ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) a :=
  fun C _ _ i _ hi hC ↦ by
    let : C.Over (Spec (.of K)) := ⟨i ≫ x⟩
    -- Under the local `Over` instance, `C ↘ Spec K` is by definition `i ≫ x`.
    have hK : C ↘ Spec (.of K) = i ≫ x := rfl
    rw [intersectionNumber_eq_finrank_mul (κ := K) i (by rw [hK, hi, Category.assoc])]
    exact mul_nonneg (Int.natCast_nonneg _) (h.intersectionNumber_nonneg i hK hC)

/-- **Nefness along a finite extension.** Let `K / k` be a finite field extension and
`x : X ⟶ Spec K`. A class is nef over `k` exactly when it is nef over `K`: the integral closed
curves of `X` over `k` and over `K` are the same, and their degrees over `k` are `[K : k] > 0`
times their degrees over `K`. -/
theorem isNef_iff_of_finiteDimensional [FiniteDimensional k K] :
    IsNef k (x ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) a ↔ IsNef K x a := by
  refine ⟨fun h C _ _ i _ hi hC ↦ ?_, IsNef.restrictScalars⟩
  let : C.Over (Spec (.of k)) :=
    ⟨(C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))⟩
  -- Under the local `Over` instance, `C ↘ Spec k` is by definition `(C ↘ Spec K) ≫ Spec.map _`.
  have hk : C ↘ Spec (.of k) =
      (C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := rfl
  have h₀ := h.intersectionNumber_nonneg i (by rw [hk, hi, Category.assoc]) hC
  rw [intersectionNumber_eq_finrank_mul i rfl] at h₀
  exact nonneg_of_mul_nonneg_right h₀ (by exact_mod_cast Module.finrank_pos)

end RestrictScalars

section Relative

variable {X Y S : Scheme.{u}}

/-- **Relative nefness** of a line-bundle class `a` on `X` for a morphism `f : X ⟶ S`: for every
point `s` of `S`, the pullback of `a` to the scheme-theoretic fibre `X_s = X ×_S Spec κ(s)` is nef
over the residue field `κ(s)`. Every point of `S` is tested, closed or not, and degrees are taken
over `κ(s)`. -/
def IsRelNef (f : X ⟶ S) (a : LineBundleClass X) : Prop :=
  ∀ s : S, IsNef (S.residueField s) (f.fiberToSpecResidueField s) (pullback (f.fiberι s) a)

/-- Relative nefness unfolded: nefness over `κ(s)` on each fibre. -/
theorem isRelNef_iff (f : X ⟶ S) (a : LineBundleClass X) :
    IsRelNef f a ↔ ∀ s : S, IsNef (S.residueField s) (f.fiberToSpecResidueField s)
      (pullback (f.fiberι s) a) :=
  Iff.rfl

/-- A relatively numerically trivial class is relatively nef. -/
theorem RelNumericallyTrivial.isRelNef {f : X ⟶ S} {a : LineBundleClass X}
    (ha : RelNumericallyTrivial f a) : IsRelNef f a :=
  fun s ↦ ((relNumericallyTrivial_iff f a).mp ha s).isNef

/-- The trivial class is relatively nef. -/
@[simp]
theorem isRelNef_one (f : X ⟶ S) : IsRelNef f (1 : LineBundleClass X) :=
  (relNumericallyTrivial_one f).isRelNef

/-- **Pullbacks from the base are relatively nef**: `f^* N` is `f`-nef for every line-bundle
class `N` on `S`, being relatively numerically trivial. -/
theorem isRelNef_pullback (f : X ⟶ S) (N : LineBundleClass S) : IsRelNef f (pullback f N) :=
  (relNumericallyTrivial_pullback f N).isRelNef

section Proper

variable {f : X ⟶ S} [IsProper f] {a b : LineBundleClass X}

/-- For proper `f`, a product of relatively nef classes is relatively nef. -/
theorem IsRelNef.mul (ha : IsRelNef f a) (hb : IsRelNef f b) : IsRelNef f (a * b) := fun s ↦ by
  rw [pullback_mul]
  exact (ha s).mul (hb s)

/-- For proper `f`, every power of a relatively nef class is relatively nef. -/
theorem IsRelNef.pow (ha : IsRelNef f a) (n : ℕ) : IsRelNef f (a ^ n) := fun s ↦ by
  rw [pullback_pow]
  exact (ha s).pow n

/-- For proper `f`, a positive power `aⁿ` of a class is relatively nef exactly when `a` is. -/
@[simp]
theorem isRelNef_pow_iff {n : ℕ} (hn : n ≠ 0) : IsRelNef f (a ^ n) ↔ IsRelNef f a :=
  forall_congr' fun s ↦ by rw [pullback_pow, isNef_pow_iff hn]

/-- For proper `f`, a class is relatively numerically trivial exactly when it and its inverse are
both relatively nef. -/
theorem relNumericallyTrivial_iff_isRelNef_and_isRelNef_inv :
    RelNumericallyTrivial f a ↔ IsRelNef f a ∧ IsRelNef f a⁻¹ := by
  rw [relNumericallyTrivial_iff, isRelNef_iff, isRelNef_iff, ← forall_and]
  exact forall_congr' fun s ↦ by rw [numericallyTrivial_iff_isNef_and_isNef_inv, pullback_inv]

/-- For proper `f`, relative nefness depends only on the class in `Num(X/S)`: twisting by a
relatively numerically trivial class `b` preserves and reflects relative nefness. -/
theorem isRelNef_mul_iff_of_relNumericallyTrivial (hb : RelNumericallyTrivial f b) :
    IsRelNef f (a * b) ↔ IsRelNef f a :=
  ⟨fun h ↦ by simpa using h.mul hb.inv.isRelNef, fun ha ↦ ha.mul hb.isRelNef⟩

variable (f) in
/-- The submonoid of relatively nef classes for a proper morphism `f : X ⟶ S`: the relative nef
cone at the level of the Picard group. -/
def relNefClasses : Submonoid (LineBundleClass X) where
  carrier := {a | IsRelNef f a}
  mul_mem' := IsRelNef.mul
  one_mem' := isRelNef_one f

/-- Membership in the submonoid of relatively nef classes is relative nefness. -/
@[simp]
theorem mem_relNefClasses : a ∈ relNefClasses f ↔ IsRelNef f a :=
  Iff.rfl

variable (f) in
/-- The relatively numerically trivial classes `Pic^τ(X/S)` are relatively nef. -/
theorem relNumericallyTrivialClasses_le_relNefClasses :
    (relNumericallyTrivialClasses f).toSubmonoid ≤ relNefClasses f :=
  fun _ ha ↦ (mem_relNumericallyTrivialClasses.mp ha).isRelNef

end Proper

/-- For the identity of `S` every class is relatively nef: there are no curves in the fibres. -/
@[simp]
theorem isRelNef_id (a : LineBundleClass S) : IsRelNef (𝟙 S) a :=
  pullback_id a ▸ isRelNef_pullback (𝟙 S) a

/-- Relative nefness restricts to closed subschemes: if `a` is `f`-nef and `j : Z ⟶ X` is a closed
immersion, then `j^* a` is `(j ≫ f)`-nef. -/
theorem IsRelNef.pullback_of_isClosedImmersion {f : X ⟶ S} (j : Y ⟶ X) [IsClosedImmersion j]
    {a : LineBundleClass X} (ha : IsRelNef f a) : IsRelNef (j ≫ f) (pullback j a) := fun s ↦ by
  rw [pullback_comp, ← Scheme.Hom.fiberCompMap_fiberι, ← pullback_comp,
    ← Scheme.Hom.fiberCompMap_fiberToSpecResidueField]
  exact (ha s).pullback_of_isClosedImmersion (j.fiberCompMap f s)

/-- **Comparison with the absolute notion.** Relative to a structure morphism `x : X ⟶ Spec k`, a
class is relatively nef exactly when it is nef over `k`: the fibre of `x` over the unique point `s`
of `Spec k` is `X` itself, and `κ(s) = k`. -/
theorem isRelNef_iff_isNef {k : Type u} [Field k] (x : X ⟶ Spec (.of k)) (a : LineBundleClass X) :
    IsRelNef x a ↔ IsNef k x a := by
  have key (s : Spec (.of k)) :
      IsNef ((Spec (.of k)).residueField s) (x.fiberToSpecResidueField s)
        (pullback (x.fiberι s) a) ↔ IsNef k x a := by
    obtain ⟨_, _, he⟩ := Spec.exists_algebra_residueField s
    rw [← isNef_iff_of_finiteDimensional (k := k), he, ← Scheme.Hom.fiber_fac,
      isNef_pullback_iff_of_isIso]
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  exact ⟨fun h ↦ (key s).mp (h s), fun h t ↦ (key t).mpr h⟩

/-- Relative to a proper structure morphism `x : X ⟶ Spec k`, the relatively nef classes are the
classes nef over `k`. -/
theorem relNefClasses_eq_nefClasses {k : Type u} [Field k] (x : X ⟶ Spec (.of k)) [IsProper x] :
    relNefClasses x = nefClasses k x :=
  Submonoid.ext fun a ↦ isRelNef_iff_isNef x a

end Relative

end LineBundleClass

namespace projectiveLine

variable (k : Type u) [Field k]

/-- **Nefness on the projective line.** The class of the twisting sheaf `𝒪(n)` on `ℙ¹_k`, which is
`(picardDegreeEquiv k).symm n` (`projectiveLine.picardDegreeEquiv_symm_apply`), is nef exactly
when `n ≥ 0`: a class on `ℙ¹_k` is nef exactly when its degree is nonnegative. -/
theorem isNef_picardDegreeEquiv_symm_iff (n : ℤ) :
    LineBundleClass.IsNef k (projectiveLine k ↘ Spec (.of k))
      ((picardDegreeEquiv k).symm n).toMul ↔ 0 ≤ n := by
  rw [LineBundleClass.isNef_iff_eulerDegree_nonneg
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k), ← picardDegreeEquiv_apply,
    AddEquiv.apply_symm_apply]

end projectiveLine

end TauCeti.AlgebraicGeometry
