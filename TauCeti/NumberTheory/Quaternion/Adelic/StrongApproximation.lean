/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.Place
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.CentralSimple.Wedderburn
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.Algebra.Quaternion.Commutator
import TauCeti.Algebra.Quaternion.Matching.Basic
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation
import TauCeti.NumberTheory.NumberField.Global.Approximation.Strong
import TauCeti.NumberTheory.Quaternion.Adelic.Cocompact
import TauCeti.NumberTheory.Quaternion.NormImage
import TauCeti.NumberTheory.Quaternion.Ramification.Adelic
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.DenseRange
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units.Unipotent
import TauCeti.Topology.Algebra.Quaternion.ReducedTrace

/-!
# Strong approximation for quaternions of reduced norm one

Let `D = ℍ[F,a,b]` be a quaternion algebra over a number field `F`, let `D¹` be the group of its
units of reduced norm `1`, and let `v` be a finite place of `F` at which `D` splits. This file
proves strong approximation for `D¹` away from `v`: the subgroup `D¹(F) D¹(F_v)` is dense in
`D¹(𝔸_F)`. The infinite places are not omitted, so this is stronger than strong approximation away
from `v` and the infinite places. The algebra may be totally definite, and it may be the matrix
algebra, for which the result is strong approximation for `SL₂`.

## Main results

* `TauCeti.QuaternionAlgebra.topologicalClosure_map_ker_sup_map_ker_eq_ker`: the closure of
  `D¹(F) D¹(F_v)` is `D¹(𝔸_F)`.
* `TauCeti.QuaternionAlgebra.exists_eq_adelicUnitEmbedding_mul_finitePlaceEmbedding_mul`:
  every element of `D¹(𝔸_F)` lies in `D¹(F) D¹(F_v) U`, for every neighbourhood `U` of `1` in
  `D¹(𝔸_F)`, and the factor in `U` can be chosen with component `1` at `v`.
* `TauCeti.QuaternionAlgebra.exists_eq_finitePart_mul`: the same factorization
  over the finite adeles.

## Implementation notes

Let `H` be the closure of `D¹(F) D¹(F_v)`. Since `Dˣ` is dense in `D(F_u)ˣ` for every place `u`, the
elements of `D(F_u)ˣ` lying in `H` form a normal subgroup.

If `D` is a division algebra, the first step is that every `x ∈ D¹(𝔸_F)` is a limit of conjugates of
elements of `H`. Local elements of reduced norm `1` are conjugate when their reduced traces agree
and are not `±2`. At each place other than `v` the reduced traces of the elements of reduced norm
`1` near `x` contain a nonempty open set. It is the ring of local integers at almost all places, and
it avoids `±2` at the infinite places. So additive strong approximation away from `v` supplies a
`t ∈ F` lying in all these sets. As `D` splits at `v`, it has an element of reduced trace `t` and
reduced norm `1` there too, and by the Hasse-Minkowski theorem `t` is the trace of an element of
`D¹(F)`. That element is conjugate to one near `x` at the places other than `v`, and an element of
`D¹(F_v)` corrects its component at `v`. As `Dˣ 𝔸_Fˣ \ D(𝔸_F)ˣ` is compact, the conjugates of `H`
form a closed set, so `x` itself is conjugate to an element of `H`. For `x` supported at one place,
normality gives `x ∈ H`.

If `D` is the matrix algebra, then `H` contains the unipotents `1 + t n` for `t ∈ 𝔸_F` and `n ∈ D`
of square zero, again by additive strong approximation. A normal subgroup of `D(F_u)ˣ` containing
an element `1 + t n` with `t n ≠ 0` contains `D¹(F_u)`.

## References

* M.-F. Vignéras, *Arithmétique des algèbres de quaternions*, Lecture Notes in Mathematics 800,
  Chapter III, Théorème 4.3.
* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Chapter 28.
* A. S. Rapinchuk, *On strong approximation for algebraic groups*, Theorem 2.3.
-/

public section

open Filter IsDedekindDomain MulAction NumberField Topology
open scoped Quaternion NumberField.AdeleRing
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

section Approximation

variable {F : Type*} [Field F] [NumberField F] {a b : Fˣ}

/-! ### Local conjugacy -/

/-- A rational quaternion of reduced norm `1` and reduced trace `t ≠ ±2` is conjugate over an
extension `K` of `F` to every quaternion of reduced norm `1` and reduced trace `t`. -/
private theorem exists_conj_map_eq {K : Type*} [Field K] [Algebra F K]
    {y : ℍ[F,(a : F),(b : F)]} {t : F} (hy : reducedTrace _ 0 _ y = t) (hy1 : normForm _ 0 _ y = 1)
    (h4 : t ^ 2 ≠ 4) {z : ℍ[K,algebraMap F K a,algebraMap F K b]}
    (hz : reducedTrace _ 0 _ z = algebraMap F K t) (hz1 : normForm _ 0 _ z = 1) :
    ∃ g : ℍ[K,algebraMap F K a,algebraMap F K b]ˣ,
      g.val * map (a : F) 0 (b : F) (algebraMap F K) rfl (map_zero _) rfl y * g⁻¹.val = z := by
  have := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSimpleRing ℍ[K,algebraMap F K a,algebraMap F K b] :=
    isSimpleRing_of_j_sq_mul_discr_ne_zero (by simp [QuadraticAlgebra.discr_def])
  have hx : reducedTrace _ 0 _ (map (a : F) 0 (b : F) (algebraMap F K) rfl (map_zero _) rfl y) =
      algebraMap F K t := by rw [reducedTrace_map, hy]
  have hx1 : normForm _ 0 _ (map (a : F) 0 (b : F) (algebraMap F K) rfl (map_zero _) rfl y) =
      1 := by rw [normForm_map, hy1, map_one]
  obtain ⟨g, hg⟩ := isConj_of_reducedTrace_eq_of_normForm_eq_of_sq_ne (hx.trans hz.symm)
    (hx1.trans hz1.symm)
    fun h ↦ h4 ((algebraMap F K).injective (by rw [map_pow, ← hx, h, hx1, mul_one, map_ofNat]))
  exact ⟨g, (Units.mul_inv_eq_iff_eq_mul _).2 hg.eq⟩

/-! ### Choosing a rational element -/

/-- The reduced traces of the quaternions of reduced norm `1` at the finite place `v` near a given
one contain a nonempty open set, which is the ring of integers of `F_v` if the neighbourhood
consists of the integral quaternions and `2`, `a` and `b` are units at `v`. -/
private theorem exists_isOpen_finite (v : HeightOneSpectrum (𝓞 F))
    {x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]}
    (hx : normForm _ 0 _ x = 1) {B : Fin 4 → Set (v.adicCompletion F)}
    (hB : ∀ k, B k ∈ 𝓝 (equivTuple _ _ _ x k)) :
    ∃ O : Set (v.adicCompletion F), IsOpen O ∧ O.Nonempty ∧
      ((v.valuation F 2 = 1 ∧ v.valuation F (a : F) = 1 ∧ v.valuation F (b : F) = 1 ∧
        ∀ k, B k = v.adicCompletionIntegers F) → O = v.adicCompletionIntegers F) ∧
      ∀ t ∈ O, ∃ z : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)],
        (∀ k, equivTuple _ _ _ z k ∈ B k) ∧ reducedTrace _ 0 _ z = t ∧ normForm _ 0 _ z = 1 := by
  by_cases h : v.valuation F 2 = 1 ∧ v.valuation F (a : F) = 1 ∧ v.valuation F (b : F) = 1 ∧
      ∀ k, B k = v.adicCompletionIntegers F
  · obtain ⟨h2, ha, hb, h⟩ := h
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    refine ⟨v.adicCompletionIntegers F, Valued.isOpen_valuationSubring _, ⟨0, zero_mem _⟩,
      fun _ ↦ rfl, fun t ht ↦ ?_⟩
    simp only [h]
    exact exists_reducedTrace_eq_normForm_eq_of_mem_adicCompletionIntegers h2 ha hb ht (one_mem _)
  · obtain ⟨O, hO, hO', hOt⟩ := exists_isOpen_forall_exists_reducedTrace_eq two_ne_zero
      ((map_ne_zero (algebraMap F _)).2 a.ne_zero) hx hB
    exact ⟨O, hO, hO', fun h' ↦ absurd h' h, fun t ht ↦ (hOt t ht).2⟩

/-- **Approximation up to local conjugacy.** Let `x` be an adelic quaternion of reduced norm `1` and
give neighbourhoods of its components that are the integral quaternions at almost all places. There
is a rational unit of reduced norm `1` with a conjugate in each of them, except possibly at a split
finite place `v₀`. -/
private theorem exists_forall_conj_mem {v₀ : HeightOneSpectrum (𝓞 F)} (h₀ : ¬IsRamifiedAt a b v₀)
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]} (hx : normForm _ 0 _ x = 1)
    (A : ∀ w : InfinitePlace F, Fin 4 → Set w.Completion)
    (B : ∀ v : HeightOneSpectrum (𝓞 F), Fin 4 → Set (v.adicCompletion F))
    (hA : ∀ w k, A w k ∈ 𝓝 (equivTuple _ _ _ (evalInfinitePlace a b w x) k))
    (hB : ∀ v k, B v k ∈ 𝓝 (equivTuple _ _ _ (evalFinitePlace a b v x) k))
    (hBv : ∀ᶠ v in cofinite, ∀ k, B v k = v.adicCompletionIntegers F) :
    ∃ y : ℍ[F,(a : F),(b : F)]ˣ, normForm _ 0 _ (y : ℍ[F,(a : F),(b : F)]) = 1 ∧
      (∀ w, ∃ g : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ, ∀ k,
        equivTuple _ _ _ (g.val * evalInfinitePlace a b w (adelicUnitEmbedding a b y) * g⁻¹.val) k ∈
          A w k) ∧
      ∀ v ≠ v₀, ∃ g : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ, ∀ k,
        equivTuple _ _ _ (g.val * evalFinitePlace a b v (adelicUnitEmbedding a b y) * g⁻¹.val) k ∈
          B v k := by
  obtain ⟨hx1, hx2⟩ := normForm_eq_one_iff_forall_evalPlace.1 hx
  choose P hP hP' hPz using fun w ↦ exists_isOpen_forall_exists_reducedTrace_eq two_ne_zero
    ((map_ne_zero (algebraMap F _)).2 a.ne_zero) (hx1 w) (hA w)
  choose Q hQ hQ' hQi hQz using fun v ↦ exists_isOpen_finite v (hx2 v) (hB v)
  have hgood {c : F} (hc : c ≠ 0) :
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, v.valuation F c = 1 :=
    eventually_cofinite.2 (HeightOneSpectrum.finite_setOfPred_valuation_ne_one hc)
  obtain ⟨t, htP, htQ⟩ :=
      GlobalNumberFields.exists_forall_algebraMap_mem_of_isOpen (.inl v₀) P Q (fun w _ ↦ hP w)
        (fun w _ ↦ hP' w) (fun v _ ↦ hQ v) (fun v _ ↦ hQ' v) <| by
    filter_upwards [hgood two_ne_zero, hgood a.ne_zero, hgood b.ne_zero, hBv] with v h2 ha hb h
      using hQi v ⟨h2, ha, hb, h⟩
  replace htP w := htP w Sum.inr_ne_inl
  replace htQ v (hv : v ≠ v₀) := htQ v (Sum.inl_injective.ne hv)
  have ht4 : t ^ 2 ≠ 4 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact fun h ↦ (hPz w _ (htP w)).1 (by rw [← map_pow, h, map_ofNat])
  rw [isRamifiedAt_iff_isEmpty_algEquiv_matrix, not_isEmpty_iff] at h₀
  obtain ⟨y, hyt, hy1⟩ := exists_reducedTrace_eq_normForm_eq_of_forall_ne (n := 1) h₀.some
    (fun v hv ↦ (hQz v _ (htQ v hv)).imp fun _ h ↦ ⟨h.2.1, h.2.2.trans (map_one _).symm⟩)
    fun w _ ↦ (hPz w _ (htP w)).2.imp fun _ h ↦ ⟨h.2.1, h.2.2.trans (map_one _).symm⟩
  lift y to ℍ[F,(a : F),(b : F)]ˣ using (isUnit_iff_normForm_isUnit _ _ _ y).2 (hy1 ▸ isUnit_one)
  refine ⟨y, hy1, fun w ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨-, z, hz, hzt, hz1⟩ := hPz w _ (htP w)
    obtain ⟨g, rfl⟩ := exists_conj_map_eq hyt hy1 ht4 hzt hz1
    exact ⟨g, fun k ↦ (evalInfinitePlace_adelicUnitEmbedding w y).symm ▸ hz k⟩
  · obtain ⟨z, hz, hzt, hz1⟩ := hQz v _ (htQ v hv)
    obtain ⟨g, rfl⟩ := exists_conj_map_eq hyt hy1 ht4 hzt hz1
    exact ⟨g, fun k ↦ (evalFinitePlace_adelicUnitEmbedding v y).symm ▸ hz k⟩

/-- Local conjugators taking the components of `y` into given neighbourhoods, which are the integral
quaternions at almost all places, come from one adelic unit. It can be chosen with component `1` at
a finite place `v₀` where nothing is required. -/
private theorem exists_units_forall_conj_mem (v₀ : HeightOneSpectrum (𝓞 F))
    {y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    {A : ∀ w : InfinitePlace F, Fin 4 → Set w.Completion}
    {B : ∀ v : HeightOneSpectrum (𝓞 F), Fin 4 → Set (v.adicCompletion F)}
    (hBv : ∀ᶠ v in cofinite, ∀ k, B v k = v.adicCompletionIntegers F)
    (hg : ∀ w, ∃ g : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ, ∀ k,
      equivTuple _ _ _ (g.val * evalInfinitePlace a b w y * g⁻¹.val) k ∈ A w k)
    (hh : ∀ v ≠ v₀, ∃ h : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ,
      ∀ k, equivTuple _ _ _ (h.val * evalFinitePlace a b v y * h⁻¹.val) k ∈ B v k) :
    ∃ G : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ,
      Units.map (evalFinitePlace a b v₀ : _ →*
        ℍ[v₀.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) G = 1 ∧
      (∀ w k, equivTuple _ _ _
        (Units.map (evalInfinitePlace a b w : _ →*
          ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) (G * y * G⁻¹)).val k ∈
            A w k) ∧
      ∀ v ≠ v₀, ∀ k, equivTuple _ _ _
        (Units.map (evalFinitePlace a b v : _ →*
          ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)])
            (G * y * G⁻¹)).val k ∈ B v k := by
  classical
  choose g hg using hg
  -- the conjugator is `1` at `v₀` and wherever `y` already lies in the box
  have hh' (v : HeightOneSpectrum (𝓞 F)) :
      ∃ h : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ,
        ((v = v₀ ∨ ∀ k, equivTuple _ _ _ (evalFinitePlace a b v y) k ∈ B v k) → h = 1) ∧
          (v ≠ v₀ → ∀ k, equivTuple _ _ _ (h.val * evalFinitePlace a b v y * h⁻¹.val) k ∈
            B v k) := by
    by_cases hv : v = v₀ ∨ ∀ k, equivTuple _ _ _ (evalFinitePlace a b v y) k ∈ B v k
    · exact ⟨1, fun _ ↦ rfl, fun hv' ↦ by simpa using hv.resolve_left hv'⟩
    · obtain ⟨h, hh⟩ := hh v (not_or.1 hv).1
      exact ⟨h, fun h ↦ absurd h hv, fun _ ↦ hh⟩
  choose h hh1 hh using hh'
  have h1 : ∀ᶠ v in cofinite, h v = 1 := by
    filter_upwards [hBv, eventually_forall_equivTuple_evalFinitePlace_mem y.val] with v hv hv'
    exact hh1 v (.inr fun k ↦ hv k ▸ hv' k)
  have hint (v : HeightOneSpectrum (𝓞 F)) (k : Fin 4) : equivTuple _ _ _
      (1 : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) k ∈
        v.adicCompletionIntegers F := by
    fin_cases k <;> simp [equivTuple_apply, one_mem, zero_mem]
  obtain ⟨G, hG, hG'⟩ := exists_units_evalPlace_eq g h
    (h1.mono fun v hv ↦ by simpa [hv] using hint v) (h1.mono fun v hv ↦ by simpa [hv] using hint v)
  refine ⟨G, (hG' v₀).trans (hh1 v₀ (.inl rfl)), fun w k ↦ ?_, fun v hv k ↦ ?_⟩
  · simpa [hG w] using hg w k
  · simpa [hG' v] using hh v hv k

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- Every neighbourhood of an adelic unit of reduced norm `1` contains a conjugate of a product of a
rational unit of reduced norm `1` and a unit of reduced norm `1` at the split place `v₀`. -/
private theorem exists_conj_mul_mem {v₀ : HeightOneSpectrum (𝓞 F)} (h₀ : ¬IsRamifiedAt a b v₀)
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : normForm _ 0 _ (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) = 1)
    {V : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    (hV : V ∈ 𝓝 (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])) :
    ∃ g : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ,
      ∃ y ∈ (Units.map (normFormMonoidHom (a : F) 0 (b : F))).ker,
      ∃ d ∈ (Units.map (normFormMonoidHom (algebraMap F (v₀.adicCompletion F) a) 0
        (algebraMap F (v₀.adicCompletion F) b))).ker,
      ((g * (adelicUnitEmbedding a b y * Units.map (finitePlaceEmbedding a b v₀) d) * g⁻¹ :
        ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
        ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) ∈ V := by
  obtain ⟨A, B, hA, hB, hBv, hAB⟩ := exists_box_subset_of_mem_nhds hV
  obtain ⟨y, hy1, hg, hh⟩ := exists_forall_conj_mem h₀ hx A B hA hB hBv
  obtain ⟨G, hG, hGA, hGB⟩ := exists_units_forall_conj_mem v₀ hBv hg hh
  let yv : ℍ[v₀.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ :=
    Units.map (evalFinitePlace a b v₀ : _ →* _) (adelicUnitEmbedding a b y)
  let xv : ℍ[v₀.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ :=
    Units.map (evalFinitePlace a b v₀ : _ →* _) x
  refine ⟨G, y, (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 hy1, yv⁻¹ * xv, ?_,
    hAB _ (fun w k ↦ ?_) fun v k ↦ ?_⟩
  · refine mul_mem (inv_mem ?_) ?_ <;> rw [mem_ker_units_map_normFormMonoidHom_iff]
    · rw [coe_unitsMap_evalFinitePlace, evalFinitePlace_adelicUnitEmbedding, normForm_map, hy1,
        map_one]
    · rw [coe_unitsMap_evalFinitePlace]
      exact (normForm_eq_one_iff_forall_evalPlace.1 hx).2 v₀
  · rw [← coe_unitsMap_evalInfinitePlace]
    simpa only [map_mul, map_inv, unitsMap_evalInfinitePlace_finitePlaceEmbedding, inv_one,
      mul_one] using hGA w k
  · rw [← coe_unitsMap_evalFinitePlace]
    obtain rfl | hv := eq_or_ne v v₀
    · have e : Units.map (evalFinitePlace a b v : _ →* _) (G * (adelicUnitEmbedding a b y *
          Units.map (finitePlaceEmbedding a b v) (yv⁻¹ * xv)) * G⁻¹) = xv := by simp [hG, yv]
      rw [e, coe_unitsMap_evalFinitePlace]
      exact mem_of_mem_nhds (hB v k)
    · simpa only [map_mul, map_inv, unitsMap_evalFinitePlace_finitePlaceEmbedding_of_ne hv, inv_one,
        mul_one] using hGB v hv k

end Approximation

/-! ### The subgroup generated by the rational and the split local points -/

section Generated

variable {F : Type*} [Field F] [NumberField F] {a b : Fˣ}

variable (a b) in
/-- The subgroup `D¹(F) D¹(F_v)` of the adelic units. -/
private noncomputable abbrev normOneRationalSplit (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ :=
  (Units.map (normFormMonoidHom (a : F) 0 (b : F))).ker.map (adelicUnitEmbedding a b) ⊔
    (Units.map (normFormMonoidHom (algebraMap F (v.adicCompletion F) a) 0
      (algebraMap F (v.adicCompletion F) b))).ker.map (Units.map (finitePlaceEmbedding a b v))

/-- The rational and the central units normalize `D¹(F) D¹(F_v)`. -/
private theorem range_le_normalizer (v : HeightOneSpectrum (𝓞 F)) :
    (adelicUnitEmbedding a b).range ⊔ (Units.map (algebraMap 𝔸[F]
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] : 𝔸[F] →*
        ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b])).range ≤
      Subgroup.normalizer (normOneRationalSplit a b v) := by
  refine le_trans (le_inf (sup_le ?_ ?_) ?_) (Subgroup.inf_normalizer_le_normalizer_sup _ _)
  · refine le_trans ?_ (Subgroup.le_normalizer_map _)
    rw [Subgroup.normalizer_eq_top, MonoidHom.range_eq_map]
  · refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    rintro _ ⟨z, rfl⟩
    refine Subgroup.mem_centralizer_iff.2 fun g _ ↦ ?_
    ext1
    rw [Units.val_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Algebra.commutes]
  · rw [Subgroup.normalizer_eq_top]
    exact le_top

/-- The elements of `D¹(F) D¹(F_v)` have reduced norm `1`. -/
private theorem normOneRationalSplit_le (v : HeightOneSpectrum (𝓞 F)) :
    normOneRationalSplit a b v ≤
      (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker := by
  refine sup_le ?_ ?_ <;> rintro _ ⟨y, hy, rfl⟩
  · rw [MonoidHom.mem_ker, units_map_normFormMonoidHom_adelicUnitEmbedding, hy, map_one]
  · exact (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 (normForm_finitePlaceEmbedding_eq_one
      ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hy))

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

omit [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]] in
/-- Let `E` be the component at a place with completion `L` and `J` the embedding of the local
points. The local points lying in a closed subgroup normalized by the rational units form a normal
subgroup, since the rational units are dense in the local ones. -/
private theorem normal_comap_of_denseRange_algebraMap {L : Type*} [Field L] [TopologicalSpace L]
    [IsTopologicalDivisionRing L] [Algebra F L] (hL : DenseRange (algebraMap F L))
    {E : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+* ℍ[L,algebraMap F L a,algebraMap F L b]}
    {J : ℍ[L,algebraMap F L a,algebraMap F L b] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    (hE : ∀ γ, Units.map (E : _ →* _) (adelicUnitEmbedding a b γ) = Units.map (map (a : F) 0
      (b : F) (algebraMap F L) rfl (map_zero _) rfl).toMonoidHom γ)
    (hJ : ∀ [TopologicalSpace ℍ[L,algebraMap F L a,algebraMap F L b]]
      [IsModuleTopology L ℍ[L,algebraMap F L a,algebraMap F L b]], Continuous J)
    (hEJ : ∀ g d, g * Units.map J d * g⁻¹ =
      Units.map J (Units.map (E : _ →* _) g * d * (Units.map (E : _ →* _) g)⁻¹))
    {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : IsClosed (H : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ))
    (hn : (adelicUnitEmbedding a b).range ≤ Subgroup.normalizer H) :
    (H.comap (Units.map J)).Normal := by
  let : TopologicalSpace ℍ[L,algebraMap F L a,algebraMap F L b] := moduleTopology L _
  have : IsModuleTopology L ℍ[L,algebraMap F L a,algebraMap F L b] := ⟨rfl⟩
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F L a) 0 (algebraMap F L b)
  exact Subgroup.normal_comap_of_denseRange (Units.continuous_map hJ)
    (denseRange_units_map _ _ _ (algebraMap F L) rfl (map_zero _) rfl hL)
    (δ := adelicUnitEmbedding a b) (fun γ u ↦ by rw [hEJ, hE]) hH fun γ ↦ hn ⟨γ, rfl⟩

/-- The local points at an infinite place lying in a closed subgroup normalized by the rational
units form a normal subgroup. -/
private theorem normal_comap_infinite
    {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : IsClosed (H : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ))
    (hn : (adelicUnitEmbedding a b).range ≤ Subgroup.normalizer H) (w : InfinitePlace F) :
    (H.comap (Units.map (infinitePlaceEmbedding a b w))).Normal :=
  normal_comap_of_denseRange_algebraMap (AbsoluteValue.Completion.denseRange_algebraMap w.val)
    (unitsMap_evalInfinitePlace_adelicUnitEmbedding w) (continuous_infinitePlaceEmbedding w)
    (mul_unitsMap_infinitePlaceEmbedding_mul_inv w) hH hn

/-- The local points at a finite place lying in a closed subgroup normalized by the rational units
form a normal subgroup. -/
private theorem normal_comap_finite
    {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : IsClosed (H : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ))
    (hn : (adelicUnitEmbedding a b).range ≤ Subgroup.normalizer H) (v : HeightOneSpectrum (𝓞 F)) :
    (H.comap (Units.map (finitePlaceEmbedding a b v))).Normal :=
  normal_comap_of_denseRange_algebraMap (v.denseRange_algebraMap F)
    (unitsMap_evalFinitePlace_adelicUnitEmbedding v) (continuous_finitePlaceEmbedding v)
    (mul_unitsMap_finitePlaceEmbedding_mul_inv v) hH hn

/-! ### Division algebras -/

/-- Every adelic unit of reduced norm `1` is a limit of conjugates of elements of the closure of
`D¹(F) D¹(F_v)`. -/
private theorem mem_closure_conj {v₀ : HeightOneSpectrum (𝓞 F)} (h₀ : ¬IsRamifiedAt a b v₀)
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : x ∈ (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker) :
    x ∈ closure {x | ∃ g, g * x * g⁻¹ ∈ (normOneRationalSplit a b v₀).topologicalClosure} := by
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  have hU' := (continuous_subtypeVal (p := (· ∈ (Units.map (normFormMonoidHom
    (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker))).continuousAt.preimage_mem_nhds
      (x := ⟨x, hx⟩) hU
  rw [(isEmbedding_units_val_ker_normFormMonoidHom _ _ _).isInducing.nhds_eq_comap, mem_comap]
    at hU'
  obtain ⟨V, hV, hVU⟩ := hU'
  obtain ⟨g, y, hy, d, hd, hm⟩ := exists_conj_mul_mem h₀
    ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hx) hV
  have hyd : adelicUnitEmbedding a b y * Units.map (finitePlaceEmbedding a b v₀) d ∈
      normOneRationalSplit a b v₀ :=
    mul_mem (Subgroup.mem_sup_left ⟨y, hy, rfl⟩) (Subgroup.mem_sup_right ⟨d, hd, rfl⟩)
  refine ⟨_, hVU (a := ⟨_, (MonoidHom.normal_ker _).conj_mem _ (normOneRationalSplit_le v₀ hyd) g⟩)
    hm, g⁻¹, Subgroup.le_topologicalClosure _ ?_⟩
  simpa [mul_assoc] using hyd

omit [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]] in
/-- Let `E` be the component at a place with completion `L` and `J` the embedding of the local
points. If every adelic unit of reduced norm `1` has a conjugate in `H` and the local points lying
in `H` form a normal subgroup, then `H` contains the local points of reduced norm `1`. -/
private theorem ker_le_comap_of_forall_exists_conj_mem {L : Type*} [CommRing L] [Algebra F L]
    {E : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+* ℍ[L,algebraMap F L a,algebraMap F L b]}
    {J : ℍ[L,algebraMap F L a,algebraMap F L b] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    (hEJ : ∀ g d, g * Units.map J d * g⁻¹ =
      Units.map J (Units.map (E : _ →* _) g * d * (Units.map (E : _ →* _) g)⁻¹))
    (hJ : ∀ {x}, normForm _ 0 _ x = 1 → normForm _ 0 _ (J x) = 1)
    {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : (H.comap (Units.map J)).Normal)
    (h : ∀ x ∈ (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker,
      ∃ g, g * x * g⁻¹ ∈ H) :
    (Units.map (normFormMonoidHom (algebraMap F L a) 0 (algebraMap F L b))).ker ≤
      H.comap (Units.map J) := by
  intro ξ hξ
  obtain ⟨g, hg⟩ := h (Units.map J ξ) <| (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 <|
    hJ ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hξ)
  rw [hEJ, ← Subgroup.mem_comap] at hg
  exact (hH.mem_comm_iff.trans (by rw [inv_mul_cancel_left])).1 hg

/-- **The case of a division algebra.** If `D` is a division algebra that splits at the finite place
`v₀`, then the closure of `D¹(F) D¹(F_{v₀})` contains `D¹(𝔸_F)`. -/
private theorem ker_le_of_isDomain [IsDomain ℍ[F,(a : F),(b : F)]] {v₀ : HeightOneSpectrum (𝓞 F)}
    (h₀ : ¬IsRamifiedAt a b v₀) :
    (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker ≤
      (normOneRationalSplit a b v₀).topologicalClosure := by
  have hn := (range_le_normalizer (a := a) (b := b) v₀).trans
    (Subgroup.normalizer_le_normalizer_topologicalClosure _)
  have hcl := (normOneRationalSplit a b v₀).isClosed_topologicalClosure
  -- the conjugates of the closure form a closed set, so they exhaust the units of reduced norm `1`
  have hconj (x) (hx : x ∈ (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0
      (algebraMap F 𝔸[F] b))).ker) :
      ∃ g, g * x * g⁻¹ ∈ (normOneRationalSplit a b v₀).topologicalClosure :=
    (Subgroup.isClosed_setOf_exists_conj_mem _ hn hcl).closure_subset (mem_closure_conj h₀ hx)
  exact ker_units_map_normFormMonoidHom_le_of_forall_place hcl
    (fun w ↦ ker_le_comap_of_forall_exists_conj_mem (mul_unitsMap_infinitePlaceEmbedding_mul_inv w)
      normForm_infinitePlaceEmbedding_eq_one
      (normal_comap_infinite hcl (le_sup_left.trans hn) w) hconj)
    fun v ↦ ker_le_comap_of_forall_exists_conj_mem (mul_unitsMap_finitePlaceEmbedding_mul_inv v)
      normForm_finitePlaceEmbedding_eq_one (normal_comap_finite hcl (le_sup_left.trans hn) v) hconj

/-! ### Split algebras -/

/-- The closure of `D¹(F) D¹(F_v)` contains the adelic unipotents `1 + t n` for rational `n`, since
`F + F_v` is dense in the adeles. -/
private theorem oneAddSMul_mem (v₀ : HeightOneSpectrum (𝓞 F)) {n : ℍ[F,(a : F),(b : F)]}
    (hn : n * n = 0) (hnt : reducedTrace _ 0 _ n = 0) (hn0 : normForm _ 0 _ n = 0)
    (hN : map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n *
      map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n = 0) (t : 𝔸[F]) :
    Units.oneAddSMul 𝔸[F] hN (.ofAdd t) ∈ (normOneRationalSplit a b v₀).topologicalClosure := by
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)
  have hcl := ((normOneRationalSplit a b v₀).isClosed_topologicalClosure).preimage
    ((Units.continuous_oneAddSMul (R := 𝔸[F]) hN).comp continuous_ofAdd)
  refine hcl.closure_subset_iff.2 ?_ ((AdeleRing.dense_range_algebraMap_add_supported
    (Set.singleton_nonempty v₀)) t)
  rintro _ ⟨_, ⟨c, rfl⟩, s, hs, rfl⟩
  refine Subgroup.le_topologicalClosure _ ?_
  rw [Function.comp_apply, ofAdd_add, map_mul]
  refine mul_mem (Subgroup.mem_sup_left ⟨Units.oneAddSMul F hn (.ofAdd c), ?_, ?_⟩)
    (Subgroup.mem_sup_right ⟨Units.map (evalFinitePlace a b v₀ : _ →* _)
      (Units.oneAddSMul 𝔸[F] hN (.ofAdd s)), ?_, ?_⟩)
  · refine (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_
    simp [normForm_one_add_smul, hnt, hn0]
  · ext1
    simp
  · refine (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_
    rw [coe_unitsMap_evalFinitePlace]
    refine (normForm_eq_one_iff_forall_evalPlace.1 ?_).2 v₀
    simp [normForm_one_add_smul, hnt, hn0]
  · have hs' : AdeleRing.placeIdempotent F (.inr v₀) * s = s := by
      obtain ⟨h1, h2⟩ := AdeleRing.mem_supported.1 hs
      refine AdeleRing.ext (fun w ↦ by simp [h1]) fun v ↦ ?_
      obtain rfl | hv := eq_or_ne v v₀
      · simp
      · simp [h2 v hv]
    rw [unitsMap_finitePlaceEmbedding_evalFinitePlace, IsIdempotentElem.unitsMap_cut_oneAddSMul,
      toAdd_ofAdd, hs']

omit [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]] in
/-- Let `E` be the component at the place `i` with completion `L` and `J` the embedding of the local
points, and let `H` contain the adelic unipotents `1 + t n` for a rational `n ≠ 0` of square zero.
If the local points lying in `H` form a normal subgroup, then `H` contains the local points of
reduced norm `1`. -/
private theorem ker_le_comap_of_oneAddSMul_mem {L : Type*} [Field L] [CharZero L] [Algebra F L]
    {i : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)}
    {E : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+* ℍ[L,algebraMap F L a,algebraMap F L b]}
    {J : ℍ[L,algebraMap F L a,algebraMap F L b] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    (hE : ∀ y, E (map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl y) =
      map (a : F) 0 (b : F) (algebraMap F L) rfl (map_zero _) rfl y)
    (hJE : ∀ x, Units.map J (Units.map (E : _ →* _) x) =
      Units.map ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem i).cut x)
    {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : (H.comap (Units.map J)).Normal)
    {n : ℍ[F,(a : F),(b : F)]} (hn0 : n ≠ 0) (hn : n * n = 0)
    (hN : map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n *
      map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n = 0)
    (h : ∀ t : 𝔸[F], Units.oneAddSMul 𝔸[F] hN (.ofAdd t) ∈ H) :
    (Units.map (normFormMonoidHom (algebraMap F L a) 0 (algebraMap F L b))).ker ≤
      H.comap (Units.map J) := by
  have : IsSimpleRing ℍ[L,algebraMap F L a,algebraMap F L b] :=
    isSimpleRing_of_j_sq_mul_discr_ne_zero (by simp [QuadraticAlgebra.discr_def])
  refine ker_units_map_normFormMonoidHom_le_of_one_add_mem
    (n := map (a : F) 0 (b : F) (algebraMap F L) rfl (map_zero _) rfl n)
    ((map_ne_zero_iff _ ((map_injective_iff ..).2 (algebraMap F L).injective)).2 hn0)
    (by rw [← map_mul, hn, map_zero])
    (u := Units.map (E : _ →* _) (Units.oneAddSMul 𝔸[F] hN (.ofAdd 1))) ?_ (by simp [hE])
  rw [Subgroup.mem_comap, hJE, IsIdempotentElem.unitsMap_cut_oneAddSMul]
  exact h _

/-- **The case of a split algebra.** If `D` is isomorphic to `M₂(F)`, then the closure of
`D¹(F) D¹(F_{v₀})` contains `D¹(𝔸_F)`, for every finite place `v₀`. -/
private theorem ker_le_of_algEquiv_matrix
    (e : ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) (v₀ : HeightOneSpectrum (𝓞 F)) :
    (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker ≤
      (normOneRationalSplit a b v₀).topologicalClosure := by
  obtain ⟨n, hn0, hn, hnt, hnn⟩ := exists_ne_zero_mul_self_eq_zero_of_algEquiv_matrix e
  have hN : map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n *
      map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n = 0 := by
    rw [← map_mul, hn, map_zero]
  have hmem := oneAddSMul_mem v₀ hn hnt hnn hN
  have hr := (le_sup_left.trans (range_le_normalizer (a := a) (b := b) v₀)).trans
    (Subgroup.normalizer_le_normalizer_topologicalClosure _)
  have hcl := (normOneRationalSplit a b v₀).isClosed_topologicalClosure
  exact ker_units_map_normFormMonoidHom_le_of_forall_place hcl
    (fun w ↦ ker_le_comap_of_oneAddSMul_mem (evalInfinitePlace_map w)
      (unitsMap_infinitePlaceEmbedding_evalInfinitePlace w) (normal_comap_infinite hcl hr w)
      hn0 hn hN hmem)
    fun v ↦ ker_le_comap_of_oneAddSMul_mem (evalFinitePlace_map v)
      (unitsMap_finitePlaceEmbedding_evalFinitePlace v) (normal_comap_finite hcl hr v)
      hn0 hn hN hmem

end Generated

/-! ### Strong approximation -/

section StrongApproximation

variable {F : Type*} [Field F] [NumberField F] {a b : Fˣ}
variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- **Strong approximation for quaternions of reduced norm one.** Let `D = ℍ[F,a,b]` be a quaternion
algebra over a number field and `v` a finite place at which `D` splits. Then `D¹(F) D¹(F_v)` is
dense in the group `D¹(𝔸_F)` of adelic units of reduced norm `1`. Here `D` may be totally definite,
and it may be split over `F`. The infinite places are not omitted. -/
theorem topologicalClosure_map_ker_sup_map_ker_eq_ker {v : HeightOneSpectrum (𝓞 F)}
    (hv : ¬IsRamifiedAt a b v) :
    ((Units.map (normFormMonoidHom (a : F) 0 (b : F))).ker.map (adelicUnitEmbedding a b) ⊔
      (Units.map (normFormMonoidHom (algebraMap F (v.adicCompletion F) a) 0
        (algebraMap F (v.adicCompletion F) b))).ker.map
          (Units.map (finitePlaceEmbedding a b v))).topologicalClosure =
      (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker := by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ (normOneRationalSplit_le v)
    (isClosed_singleton.preimage (continuous_units_map_normFormMonoidHom ..))) ?_
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  rcases IsSimpleRing.isDomain_or_nonempty_algEquiv_matrix (K := F) (A := ℍ[F,(a : F),(b : F)])
    Nat.prime_two (finrank_eq_four _ _ _) with hD | ⟨⟨e⟩⟩
  · exact ker_le_of_isDomain hv
  · exact ker_le_of_algEquiv_matrix e v

/-- Dividing an adelic unit by its component at `v` maps the units of reduced norm `1` to
themselves, continuously. -/
private theorem tendsto_inv_finitePlaceEmbedding_mul (v : HeightOneSpectrum (𝓞 F)) :
    Tendsto (fun y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ↦
        (Units.map (finitePlaceEmbedding a b v) (Units.map (evalFinitePlace a b v : _ →* _) y))⁻¹ *
          y)
      (𝓝[(Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker] 1)
      (𝓝[(Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0
        (algebraMap F 𝔸[F] b))).ker] 1) := by
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)
  let : TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    moduleTopology (v.adicCompletion F) _
  have : IsModuleTopology (v.adicCompletion F)
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] := ⟨rfl⟩
  have hc := ((Units.continuous_map (continuous_finitePlaceEmbedding (a := a) (b := b) v)).comp
    (Units.continuous_map (f := (evalFinitePlace a b v : _ →* _))
      (continuous_evalFinitePlace v))).inv.mul continuous_id
  refine tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine mul_mem (inv_mem ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_)) hy
  rw [Units.coe_map, coe_unitsMap_evalFinitePlace]
  exact normForm_finitePlaceEmbedding_eq_one ((normForm_eq_one_iff_forall_evalPlace.1
    ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hy)).2 v)

/-- **Strong approximation as a factorization.** If `D = ℍ[F,a,b]` splits at the finite place `v`
and `U` is a neighbourhood of `1` in the group `D¹(𝔸_F)`, then every `x ∈ D¹(𝔸_F)` is a product
`γ d u` with `γ ∈ D¹(F)`, `d ∈ D¹(F_v)` and an element `u ∈ U` with component `1` at `v`. -/
theorem exists_eq_adelicUnitEmbedding_mul_finitePlaceEmbedding_mul
    {v : HeightOneSpectrum (𝓞 F)} (hv : ¬IsRamifiedAt a b v)
    {U : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hU : U ∈ 𝓝[(Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker]
      1) {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : normForm _ 0 _ (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) = 1) :
    ∃ γ : ℍ[F,(a : F),(b : F)]ˣ, normForm _ 0 _ (γ : ℍ[F,(a : F),(b : F)]) = 1 ∧
      ∃ d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ,
        normForm _ 0 _ d.val = 1 ∧
        ∃ u ∈ U, evalFinitePlace a b v u = 1 ∧
          x = adelicUnitEmbedding a b γ * Units.map (finitePlaceEmbedding a b v) d * u := by
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)
  have hx := (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 hx
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (tendsto_inv_finitePlaceEmbedding_mul v hU)
  have hx' : x ∈ closure (normOneRationalSplit a b v : Set _) := by
    rw [← Subgroup.topologicalClosure_coe, topologicalClosure_map_ker_sup_map_ker_eq_ker hv]
    exact hx
  have hV' : (fun y ↦ y⁻¹ * x) ⁻¹' V ∈ 𝓝 x :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hV)
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 hx' _ hV'
  have hyk := mul_mem (inv_mem (normOneRationalSplit_le v hy)) hx
  obtain ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hy
  obtain ⟨z, hzV, hzk, rfl⟩ : ∃ z ∈ V, z ∈ (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0
      (algebraMap F 𝔸[F] b))).ker ∧
        x = adelicUnitEmbedding a b γ * Units.map (finitePlaceEmbedding a b v) d * z :=
    ⟨_, hyV, hyk, (mul_inv_cancel_left _ _).symm⟩
  -- move the component of `z` at `v` into the factor `d`
  refine ⟨γ, (mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hγ,
    d * Units.map (evalFinitePlace a b v : _ →* _) z, ?_, _, hVU ⟨hzV, hzk⟩, ?_, ?_⟩
  · rw [Units.val_mul, normForm_mul, (mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hd, one_mul,
      coe_unitsMap_evalFinitePlace]
    exact (normForm_eq_one_iff_forall_evalPlace.1
      ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hzk)).2 v
  · rw [← coe_unitsMap_evalFinitePlace, map_mul, map_inv,
      unitsMap_evalFinitePlace_finitePlaceEmbedding, inv_mul_cancel, Units.val_one]
  · simp only [map_mul, mul_assoc, mul_inv_cancel_left]

variable
  [TopologicalSpace ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
  [IsModuleTopology (FiniteAdeleRing (𝓞 F) F)
    ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]

omit [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]] in
/-- **Strong approximation over the finite adeles.** If `D = ℍ[F,a,b]` splits at the finite place
`v` and `U` is a neighbourhood of `1` in `D¹(𝔸_{F,f})`, for instance an open subgroup, then
every `x ∈ D¹(𝔸_{F,f})` is a product `γ d u` with `γ ∈ D¹(F)`, `d ∈ D¹(F_v)` and an element `u ∈ U`
with component `1` at `v`. So for an open subgroup `U^v` of the group of finite adelic points away
from `v`, one gets `D¹(𝔸_{F,f}) = D¹(F) D¹(F_v) U^v` by taking for `U` the preimage of `U^v`. The
first two factors are the finite parts of the adelic ones. -/
theorem exists_eq_finitePart_mul
    {v : HeightOneSpectrum (𝓞 F)} (hv : ¬IsRamifiedAt a b v)
    {U : Set ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ}
    (hU : U ∈ 𝓝[(Units.map (normFormMonoidHom (algebraMap F (FiniteAdeleRing (𝓞 F) F) a) 0
      (algebraMap F (FiniteAdeleRing (𝓞 F) F) b))).ker] 1)
    {x : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ}
    (hx : normForm _ 0 _ x.val = 1) :
    ∃ γ : ℍ[F,(a : F),(b : F)]ˣ, normForm _ 0 _ (γ : ℍ[F,(a : F),(b : F)]) = 1 ∧
      ∃ d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ,
        normForm _ 0 _ d.val = 1 ∧
        ∃ u ∈ U, map _ 0 _
          (FiniteAdeleRing.proj F v : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F)
          (by rw [RingHom.coe_coe, AlgHomClass.commutes]) (map_zero _)
          (by rw [RingHom.coe_coe, AlgHomClass.commutes]) u.val =
            (1 : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) ∧
          x = Units.map (finitePart a b : _ →* _)
            (adelicUnitEmbedding a b γ * Units.map (finitePlaceEmbedding a b v) d) * u := by
  let : TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] := moduleTopology 𝔸[F] _
  have : IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] := ⟨rfl⟩
  obtain ⟨x, rfl, hx'⟩ := exists_unitsMap_finitePart_eq hx
  have hπ : Tendsto (Units.map (finitePart a b : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →*
        ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]))
      (𝓝[(Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker] 1)
      (𝓝[(Units.map (normFormMonoidHom (algebraMap F (FiniteAdeleRing (𝓞 F) F) a) 0
        (algebraMap F (FiniteAdeleRing (𝓞 F) F) b))).ker] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((Units.continuous_map continuous_finitePart).tendsto' 1 1
      (map_one _)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_
    rw [coe_unitsMap_finitePart, normForm_finitePart,
      (mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hy, Prod.snd_one]
  obtain ⟨γ, hγ, d, hd, u, hu, huv, rfl⟩ :=
    exists_eq_adelicUnitEmbedding_mul_finitePlaceEmbedding_mul hv (hπ hU) hx'
  refine ⟨γ, hγ, d, hd, _, hu, ?_, map_mul ..⟩
  rw [coe_unitsMap_finitePart, map_proj_finitePart, huv]

end StrongApproximation

end TauCeti.QuaternionAlgebra
