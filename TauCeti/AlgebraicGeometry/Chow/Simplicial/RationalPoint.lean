/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Complex
import TauCeti.Algebra.Algebra.Hom
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PrimeElement
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.UniversallyClosed
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Rational points in Bloch's cycle complex of a field

Let `k` be a field. A `k`-rational point of the algebraic `n`-simplex over `k` is given by its
barycentric coordinates, elements `t_0, …, t_n` of `k` with sum `1`. If no `t_i` is zero, the point
lies on no face, so it is a face-admissible zero-cycle: an element of the term of degree `n` of the
complex `z^n(k, •)`, which is `Chow.simplicialCycleComplex k (Spec k) (-n)` in the grading by
dimension. These points are the cycles which represent symbols in Milnor K-theory.

Relations between the classes of rational points come from curves. Let `Spec A` be an affine curve
with a closed embedding in the `(n+1)`-simplex, given by generators `t_0, …, t_{n+1}` of the algebra
`A` with sum `1`. If the zeros of the functions `t_i` are rational points with principal maximal
ideals, and no two of the functions have a common zero, then the curve is face-admissible, and its
faces are the divisors of the functions `t_i`, as sums of rational points. The alternating sum of
these faces is therefore a boundary in Bloch's complex. This is stated for a factorisation of the
`t_i` in `A`, so that applications need only algebra.

## Main declarations

* `Chow.simplexPoint`: the rational point of the simplex with given barycentric coordinates, which
  are determined by the point (`Chow.simplexPoint_inj`), with its image under the maps of simplices
  (`Chow.simplexMap_simplexPoint`).
* `Chow.simplexPointCycle`: the zero-cycle of a rational point, defined to be zero for points on the
  faces.
* `Chow.exists_simplicialFace_eq_sum_simplexPointCycle`: the faces of a curve whose barycentric
  coordinates have rational zeros.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
* B. Totaro, *Milnor K-theory is the simplest part of algebraic K-theory*, K-Theory 6 (1992),
  177–189, for the use of explicit parametrised curves, in the cubical complex.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {k : Type u} [Field k] {m n : ℕ}

/-! ### Values of the coordinates at points -/

section Coordinates

variable {A : Type u} [CommRing A] [Algebra k A]

/-- A coordinate `t_i` of an `A`-valued point of the simplex lies in the prime ideal `w` exactly
when it vanishes at the image of `w`. -/
private lemma mem_asIdeal_iff_notMem_basicOpen {t : Fin (n + 1) → A} (ht : ∑ i, t i = 1)
    (w : Spec (.of A)) (i : Fin (n + 1)) :
    t i ∈ w.asIdeal ↔ simplexHomOfAlgebra k t w ∉
      𝔸(ULift.{u} (Fin n); Spec (.of k)).basicOpen (simplexCoord _ n i) := by
  rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top,
    simplexHomOfAlgebra_appTop_simplexCoord k ht, basicOpen_eq_of_affine]
  exact (not_congr (PrimeSpectrum.mem_basicOpen _ w)).trans not_not |>.symm

/-- If the image of the prime ideal `w` lies on an iterated face, then `w` contains the coordinates
of the opposite vertices. -/
private lemma mem_asIdeal_of_notMem_range {t : Fin (n + 1) → A} (ht : ∑ i, t i = 1)
    {w : Spec (.of A)} {φ : Fin (m + 1) → Fin (n + 1)} {y : 𝔸(ULift.{u} (Fin m); Spec (.of k))}
    (h : simplexMap _ φ y = simplexHomOfAlgebra k t w) {i : Fin (n + 1)} (hi : i ∉ Set.range φ) :
    t i ∈ w.asIdeal := by
  have h0 : ({l | φ l = i} : Finset (Fin (m + 1))) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun l _ hl ↦ hi ⟨l, hl⟩
  rw [mem_asIdeal_iff_notMem_basicOpen (k := k) ht, ← h, ← Scheme.Hom.mem_preimage,
    Scheme.preimage_basicOpen_top, simplexMap_appTop_simplexCoord, h0, Finset.sum_empty,
    Scheme.basicOpen_zero, TopologicalSpace.Opens.mem_bot, not_false_eq_true]
  trivial

end Coordinates

/-! ### Rational points -/

variable (k) in
/-- The `k`-rational point of the algebraic `n`-simplex over `k` with barycentric coordinates
`t_0, …, t_n`, for elements `t_i` of `k` with sum `1`. -/
def simplexPoint (t : Fin (n + 1) → k) : 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  simplexHomOfAlgebra k t (genericPoint (Spec (.of k)))

/-- The rational point with coordinates `t` is the image of the point of `Spec k` under the
`k`-valued point `t` of the simplex. -/
lemma simplexPoint_eq_simplexHomOfAlgebra_genericPoint (t : Fin (n + 1) → k) :
    simplexPoint k t = simplexHomOfAlgebra k t (genericPoint (Spec (.of k))) := by
  rw [simplexPoint]

/-- A rational point of the simplex determines its barycentric coordinates. -/
lemma simplexPoint_inj {t t' : Fin (n + 1) → k} (ht : ∑ i, t i = 1) (ht' : ∑ i, t' i = 1) :
    simplexPoint k t = simplexPoint k t' ↔ t = t' := by
  have hs (t : Fin (n + 1) → k) := (simplexHomOfAlgebra_over k t).trans (Spec.map_algebraMap_self k)
  have h := comp_eq_comp_iff_of_section (hs t) (hs t') (𝟙 _) (genericPoint (Spec (.of k)))
  rw [Category.id_comp, Category.id_comp, simplexHomOfAlgebra_inj k ht ht'] at h
  exact h.symm

/-- The `A`-valued point `t` of the simplex sends the point of `Spec A` given by a homomorphism `e`
to `k` to the rational point with coordinates `e (t_i)`. -/
@[simp]
lemma simplexHomOfAlgebra_kernelPoint {A : Type u} [CommRing A] [Algebra k A] (e : A →ₐ[k] k)
    (t : Fin (n + 1) → A) : simplexHomOfAlgebra k t e.kernelPoint = simplexPoint k (e ∘ t) := by
  rw [← e.specMap_apply_eq_kernelPoint (genericPoint (Spec (.of k))), ← Scheme.Hom.comp_apply,
    specMap_simplexHomOfAlgebra, simplexPoint]

/-- The morphism of simplices induced by a map `φ` of vertices sends the rational point with
coordinates `t` to the one whose coordinate `i` is the sum of the `t_l` for the vertices `l`
over `i`. -/
lemma simplexMap_simplexPoint {t : Fin (m + 1) → k} (ht : ∑ i, t i = 1)
    (φ : Fin (m + 1) → Fin (n + 1)) :
    simplexMap _ φ (simplexPoint k t) = simplexPoint k fun i ↦ ∑ l with φ l = i, t l := by
  rw [simplexPoint, simplexPoint, ← Scheme.Hom.comp_apply, simplexHomOfAlgebra_comp_simplexMap k ht]

/-- A rational point with `t_i = 0` is the image of the point of the face opposite to the vertex `i`
with the remaining coordinates. -/
lemma simplexMap_succAbove_simplexPoint {t : Fin (n + 2) → k} (ht : ∑ i, t i = 1)
    {i : Fin (n + 2)} (hi : t i = 0) :
    simplexMap _ i.succAbove (simplexPoint k (t ∘ i.succAbove)) = simplexPoint k t := by
  rw [simplexPoint, simplexPoint, ← Scheme.Hom.comp_apply,
    simplexHomOfAlgebra_comp_simplexMap_succAbove k ht hi]

/-- A rational point off the faces of the simplex is a face-admissible zero-cycle. -/
private lemma simplexPoint_mem_admissibleSimplexPoints {t : Fin (n + 1) → k} (ht : ∑ i, t i = 1)
    (h0 : ∀ i, t i ≠ 0) :
    simplexPoint k t ∈ admissibleSimplexPoints (Spec (.of k)) (-(n : ℤ)) n := by
  have hcl : IsClosed {simplexPoint k t} := by
    rw [simplexPoint, Subsingleton.elim (genericPoint (Spec (.of k))) (IsLocalRing.closedPoint k)]
    exact isClosed_singleton_of_section
      ((simplexHomOfAlgebra_over k t).trans (Spec.map_algebraMap_self k))
  have hh := Scheme.height_eq_zero_iff_isClosed_singleton.mpr hcl
  refine mem_admissibleSimplexPoints_iff.mpr ⟨mem_pointsOfDimension.mpr ⟨0, hh, by simp⟩, ?_⟩
  refine isAdmissibleSimplexSupport_iff.mpr fun m φ y hy ↦ ?_
  rw [hcl.closure_eq, Set.mem_preimage, Set.mem_singleton_iff] at hy
  obtain hmn | hmn : m < n ∨ m = n := by
    have := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_fin] at this
    omega
  · -- A proper face does not contain the point.
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range φ := by
      by_contra! h
      have := Fintype.card_le_of_surjective φ h
      simp only [Fintype.card_fin] at this
      omega
    have h := mem_asIdeal_of_notMem_range ht hy hi
    rw [genericPoint_eq_bot_of_affine] at h
    exact absurd h (h0 i)
  · subst hmn
    refine ⟨0, ?_, by simp⟩
    have := isClosedImmersion_simplexMap (S := Spec (.of k)) φ.injective
    rw [← (simplexMap _ φ).height_apply_eq_height, hy, hh, Nat.cast_zero]

open scoped Classical in
variable (k) in
/-- The face-admissible zero-cycle on the algebraic `n`-simplex over `k` given by the rational point
with barycentric coordinates `t_0, …, t_n`. It is zero by definition if the point lies on a face,
that is if `t_i = 0` for some `i`, or if the sum of the `t_i` is not `1`. -/
def simplexPointCycle (t : Fin (n + 1) → k) :
    simplicialCycles (Spec (.of k)) (-(n : ℤ)) n :=
  if h : ∑ i, t i = 1 ∧ ∀ i, t i ≠ 0 then
    ⟨Function.locallyFinsuppWithin.single (simplexPoint k t) 1,
      single_mem_simplicialCycles_iff.mpr (.inr (simplexPoint_mem_admissibleSimplexPoints h.1 h.2))⟩
  else 0

/-- The cycle of a rational point off the faces is the point with multiplicity one. -/
lemma coe_simplexPointCycle [DecidableEq 𝔸(ULift.{u} (Fin n); Spec (.of k))] {t : Fin (n + 1) → k}
    (ht : ∑ i, t i = 1) (h0 : ∀ i, t i ≠ 0) :
    (simplexPointCycle k t : AlgebraicCycle _ ℤ) =
      Function.locallyFinsuppWithin.single (simplexPoint k t) 1 := by
  rw [simplexPointCycle, dite_eq_left ⟨ht, h0⟩]
  convert rfl

/-- Points on the faces give the zero cycle. -/
lemma simplexPointCycle_eq_zero {t : Fin (n + 1) → k} {i : Fin (n + 1)} (h : t i = 0) :
    simplexPointCycle k t = 0 :=
  dite_eq_right fun h' ↦ h'.2 i h

/-- The cycle is zero if the sum of the coordinates is not `1`. -/
lemma simplexPointCycle_eq_zero_of_sum_ne_one {t : Fin (n + 1) → k} (h : ∑ i, t i ≠ 1) :
    simplexPointCycle k t = 0 :=
  dite_eq_right fun h' ↦ h h'.1

/-! ### Curves whose faces are rational points -/

section Curve

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {ι : Type*} {e : ι → A →ₐ[k] k}
  {p : ι → A}

/-- If `A` has dimension one, then a generator of the kernel of a homomorphism to `k` is not
zero. -/
private lemma ne_zero_of_ker_eq_span (hA : ringKrullDim A = 1) {e : A →ₐ[k] k} {p : A}
    (hp : RingHom.ker (e : A →+* k) = Ideal.span {p}) : p ≠ 0 := by
  rintro rfl
  have hm := AlgHom.ker_isMaximal e
  rw [hp, Ideal.span_singleton_zero] at hm
  have hf : IsField A := by
    by_contra h
    exact Ring.ne_bot_of_isMaximal_of_not_isField hm h rfl
  rw [ringKrullDim_eq_zero_of_isField hf] at hA
  exact zero_ne_one hA

omit [IsDomain A] in
/-- A prime ideal containing the product of a unit and of generators of kernels of homomorphisms to
`k` is one of these kernels. -/
private lemma exists_eq_kernelPoint_of_mem
    (hp : ∀ a, RingHom.ker (e a : A →+* k) = Ideal.span {p a}) {u : Aˣ}
    {s : Multiset ι} {w : Spec (.of A)} (h : u * (s.map p).prod ∈ w.asIdeal) :
    ∃ a ∈ s, w = (e a).kernelPoint := by
  rw [Ideal.unit_mul_mem_iff_mem _ u.isUnit, w.isPrime.multiset_prod_mem_iff_exists_mem] at h
  obtain ⟨_, hx, haw⟩ := h
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  refine ⟨a, ha, PrimeSpectrum.ext ?_⟩
  have hm := AlgHom.ker_isMaximal (e a)
  rw [AlgHom.kernelPoint_asIdeal]
  refine (hm.eq_of_le w.isPrime.ne_top ?_).symm
  rwa [hp, Ideal.span_singleton_le_iff_mem]

/-- The order of vanishing on `Spec A` of the product of a unit and of generators of kernels of
homomorphisms to `k`. -/
private lemma ord_mul_prod [IsNoetherianRing A] [DecidableEq (Spec (.of A))]
    (hp : ∀ a, RingHom.ker (e a : A →+* k) = Ideal.span {p a}) (hp0 : ∀ a, p a ≠ 0) (u : Aˣ)
    (s : Multiset ι) (w : Spec (.of A)) :
    (Spec (.of A)).ord (algebraMap A (Spec (.of A)).functionField (u * (s.map p).prod)) w =
      (s.map fun a ↦ if w = (e a).kernelPoint then 1 else 0).sum := by
  have hinj := IsFractionRing.injective A (Spec (.of A)).functionField
  have hne (x : A) (hx : x ≠ 0) : algebraMap A (Spec (.of A)).functionField x ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hx
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.map_zero, Multiset.sum_zero,
      ← germToFunctionField_ΓSpecIso_inv]
    exact Scheme.ord_of_isUnit (u.isUnit.map (Scheme.ΓSpecIso (.of A)).inv.hom) trivial
  | cons a s ih =>
    have hprime : Prime (p a) := by
      rw [← Ideal.span_singleton_prime (hp0 a), ← hp]
      exact RingHom.ker_isPrime _
    have hs : (u : A) * (s.map p).prod ≠ 0 := mul_ne_zero u.ne_zero <|
      Multiset.prod_ne_zero fun h ↦ by
        obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
        exact hp0 b hb
    have hdiv := congr($(AlgebraicCycle.div_eq_single_of_prime hprime
      ((e a).kernelPoint_asIdeal.trans (hp a))
      (r := Units.mk0 _ (hne _ (hp0 a))) rfl) w)
    rw [AlgebraicCycle.div_apply, Function.locallyFinsuppWithin.single_apply, Units.val_mk0] at hdiv
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul,
      Scheme.ord_mul (hne _ (hp0 a)) (hne _ hs), ih, hdiv, Multiset.map_cons,
      Multiset.sum_cons]

/-- A closed curve in the simplex is face-admissible if its barycentric coordinates are nonzero and
no two of them have a common zero. -/
private lemma single_mem_simplicialCycles_of_curve
    [DecidableEq 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of k))] (hA : ringKrullDim A = 1)
    {t : Fin (n + 2) → A} (ht : ∑ i, t i = 1) [IsClosedImmersion (simplexHomOfAlgebra k t)]
    (ht0 : ∀ i, t i ≠ 0)
    (hdisj : ∀ (w : Spec (.of A)) (i j), i ≠ j → t i ∈ w.asIdeal → t j ∉ w.asIdeal) :
    Function.locallyFinsuppWithin.single
      (simplexHomOfAlgebra k t (genericPoint (Spec (.of A)))) 1 ∈
        simplicialCycles (Spec (.of k)) (-(n : ℤ)) (n + 1) := by
  have hgenpt : height (genericPoint (Spec (.of A))) = 1 := by
    have := (genericPoint_spec (Spec (.of A))).height_eq_topologicalKrullDim
    rw [topologicalKrullDim_Spec, hA] at this
    exact_mod_cast this
  refine single_mem_simplicialCycles_iff.mpr (.inr (mem_admissibleSimplexPoints_iff.mpr
    ⟨mem_pointsOfDimension.mpr ⟨1, ?_, by push_cast; ring⟩, ?_⟩))
  · rw [(simplexHomOfAlgebra k t).height_apply_eq_height, hgenpt, Nat.cast_one]
  refine isAdmissibleSimplexSupport_iff.mpr fun m φ y hy ↦ ?_
  rw [Scheme.Hom.closure_singleton_apply_genericPoint] at hy
  obtain ⟨w, hw⟩ := hy
  have := isClosedImmersion_simplexMap (S := Spec (.of k)) φ.injective
  have hh : height y = height w := by
    rw [← (simplexMap _ φ).height_apply_eq_height,
      ← (simplexHomOfAlgebra k t).height_apply_eq_height, hw]
  have hcard : (Set.range φ)ᶜ.ncard + (m + 1) = n + 2 := by
    have := Set.ncard_add_ncard_compl (Set.range φ)
    rw [Set.ncard_range_of_injective φ.injective, Nat.card_fin, Nat.card_fin] at this
    omega
  obtain h0 | h1 | h2 : (Set.range φ)ᶜ.ncard = 0 ∨ (Set.range φ)ᶜ.ncard = 1 ∨
      1 < (Set.range φ)ᶜ.ncard := by omega
  · refine ⟨1, ?_, by push_cast; omega⟩
    rw [hh, Nat.cast_one, ← hgenpt]
    exact height_mono (Scheme.le_iff_specializes.mpr ((genericPoint_spec _).specializes trivial))
  · obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp h1
    have hi : i ∉ Set.range φ := (Set.ext_iff.mp hi i).mpr rfl
    refine ⟨0, ?_, by push_cast; omega⟩
    have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hA.le
    rw [hh, Nat.cast_zero, Scheme.height_eq_zero_iff_isClosed_singleton.mpr
      (isClosed_singleton_of_mem_asIdeal (ht0 i) (mem_asIdeal_of_notMem_range ht hw.symm hi))]
  · obtain ⟨i, j, hi, hj, hij⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h2
    exact absurd (mem_asIdeal_of_notMem_range ht hw.symm hj)
      (hdisj w i j hij (mem_asIdeal_of_notMem_range ht hw.symm hi))

omit [IsDomain A] in
/-- The multiplicity at `y` of a sum of rational points on the face opposite to the vertex `i`,
which are zeros of the coordinate `t_i` on a curve. -/
private lemma sum_simplexPointCycle_apply [DecidableEq 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of k))]
    {t : Fin (n + 2) → A} (ht : ∑ i, t i = 1) {i : Fin (n + 2)} {s : Multiset ι}
    (h0 : ∀ a ∈ s, e a (t i) = 0) (hne : ∀ a ∈ s, ∀ j ≠ i, e a (t j) ≠ 0)
    (y : 𝔸(ULift.{u} (Fin n); Spec (.of k))) :
    ((s.map fun a ↦ simplexPointCycle k (e a ∘ t ∘ i.succAbove)).sum : AlgebraicCycle _ ℤ) y =
      (s.map fun a ↦ if simplexMap _ i.succAbove y = simplexHomOfAlgebra k t (e a).kernelPoint
        then (1 : ℤ) else 0).sum := by
  classical
  let ev : simplicialCycles (Spec (.of k)) (-(n : ℤ)) n →+ ℤ :=
    AddMonoidHom.mk' (fun α ↦ α.val y) fun _ _ ↦ rfl
  have hev (α) : ev α = (α : AlgebraicCycle _ ℤ) y := rfl
  rw [← hev, map_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha ↦ ?_)
  have h1 : ∑ l, (e a ∘ t) l = 1 := by simp [← map_sum, ht]
  have h1' : ∑ l, (e a ∘ t ∘ i.succAbove) l = 1 := by
    simpa only [Fin.sum_univ_succAbove _ i, Function.comp_apply, h0 a ha, zero_add] using h1
  have hpt : simplexMap _ i.succAbove (simplexPoint k (e a ∘ t ∘ i.succAbove)) =
      simplexHomOfAlgebra k t (e a).kernelPoint := by
    rw [simplexHomOfAlgebra_kernelPoint]
    exact simplexMap_succAbove_simplexPoint h1 (h0 a ha)
  have := isClosedImmersion_simplexMap (S := Spec (.of k)) (Fin.succAbove_right_injective (p := i))
  rw [Function.comp_apply, hev, coe_simplexPointCycle h1' fun l ↦ hne a ha _ (Fin.succAbove_ne i l),
    Function.locallyFinsuppWithin.single_apply, ← hpt]
  simp only [(simplexMap (Spec (.of k)) i.succAbove).isClosedEmbedding.injective.eq_iff]

/-- **The faces of a curve whose coordinates have rational zeros.** Let `A` be a domain of dimension
one over the field `k`, with a family of homomorphisms `e_a : A → k` whose kernels are principal,
generated by `p_a`. Let `t_0, …, t_{n+1}` be generators of the algebra `A` with sum `1`, that is, a
closed embedding of the curve `Spec A` in the `(n+1)`-simplex. If `t_i` is, up to a unit, the
product of the `p_a` over a multiset `s_i`, and no other coordinate vanishes at these points, then
the curve, with multiplicity one, is a face-admissible cycle `C`, and its face `t_i = 0` is the sum
over `s_i` of the rational points with the remaining coordinates `e_a(t_j)`. As a cycle, the curve
is given by the image of the generic point of `Spec A`. -/
theorem exists_simplicialFace_eq_sum_simplexPointCycle
    [DecidableEq 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of k))] (hA : ringKrullDim A = 1)
    (hp : ∀ a, RingHom.ker (e a : A →+* k) = Ideal.span {p a}) {t : Fin (n + 2) → A}
    (ht : ∑ i, t i = 1) (hgen : Algebra.adjoin k (Set.range t) = ⊤)
    {s : Fin (n + 2) → Multiset ι} (hs : ∀ i, Associated ((s i).map p).prod (t i))
    (hne : ∀ i, ∀ a ∈ s i, ∀ j ≠ i, e a (t j) ≠ 0) :
    ∃ C : simplicialCycles (Spec (.of k)) (-(n : ℤ)) (n + 1),
      (C : AlgebraicCycle _ ℤ) = Function.locallyFinsuppWithin.single
        (simplexHomOfAlgebra k t (genericPoint (Spec (.of A)))) 1 ∧
      ∀ i, simplicialFace k _ i C =
        ((s i).map fun a ↦ simplexPointCycle k (e a ∘ t ∘ i.succAbove)).sum := by
  classical
  choose u hs using hs
  replace hs (i) : t i = u i * ((s i).map p).prod := by rw [← hs, mul_comm]
  have hp0 (a) : p a ≠ 0 := ne_zero_of_ker_eq_span hA (hp a)
  have : Algebra.FiniteType k A :=
    ⟨⟨(Set.finite_range t).toFinset, by rw [Set.Finite.coe_toFinset, hgen]⟩⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hf := (isClosedImmersion_simplexHomOfAlgebra_iff k ht).mpr hgen
  have ht0 (i) : t i ≠ 0 := by
    rw [hs]
    refine mul_ne_zero (u i).ne_zero (Multiset.prod_ne_zero fun h ↦ ?_)
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
    exact hp0 b hb
  have hC := single_mem_simplicialCycles_of_curve (k := k) hA ht ht0 fun w i j hij hi hj ↦ by
    obtain ⟨a, ha, rfl⟩ := exists_eq_kernelPoint_of_mem hp (hs i ▸ hi)
    rw [AlgHom.kernelPoint_asIdeal] at hj
    exact hne i a ha j hij.symm hj
  refine ⟨⟨_, hC⟩, rfl, fun i ↦ Subtype.ext (Function.locallyFinsuppWithin.ext fun y ↦ ?_)⟩
  have h0 (a) (ha : a ∈ s i) : e a (t i) = 0 := by
    have : e a (p a) = 0 := by
      rw [← RingHom.coe_coe, ← RingHom.mem_ker, hp]
      exact Ideal.mem_span_singleton_self _
    rw [hs, map_mul, map_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, this⟩), mul_zero]
  rw [sum_simplexPointCycle_apply ht h0 (hne i), coe_simplicialFace, principalRestriction_apply]
  by_cases hy : ∃ w, simplexHomOfAlgebra k t w = simplexMap _ i.succAbove y
  · obtain ⟨w, hw⟩ := hy
    rw [← hw, principalIntersection_single_apply, simplexHomOfAlgebra_appTop_simplexCoord k ht i,
      germToFunctionField_ΓSpecIso_inv, hs, ord_mul_prod hp hp0]
    simp only [(simplexHomOfAlgebra k t).isClosedEmbedding.injective.eq_iff]
  · rw [principalIntersection_single_apply_of_not_specializes, eq_comm]
    · refine Multiset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact ite_eq_right fun h ↦ hy ⟨_, h.symm⟩
    · rwa [specializes_iff_mem_closure, Scheme.Hom.closure_singleton_apply_genericPoint]

end Curve

end TauCeti.AlgebraicGeometry.Chow
