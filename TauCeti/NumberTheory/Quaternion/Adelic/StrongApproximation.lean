/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.Place
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.Algebra.Quaternion.Commutator
import TauCeti.Algebra.Quaternion.Matching.Basic
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation
import TauCeti.NumberTheory.Quaternion.Adelic.Cocompact
import TauCeti.NumberTheory.Quaternion.NormImage
import TauCeti.NumberTheory.Quaternion.Ramification.Adelic
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.Topology.Algebra.Algebra.Idempotent.Cut
import TauCeti.Topology.Algebra.Algebra.Nilpotent
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Subgroup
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
  `D¹(𝔸_F) = D¹(F) D¹(F_v) U` for every neighbourhood `U` of `1` in `D¹(𝔸_F)`.
* `TauCeti.QuaternionAlgebra.exists_eq_finitePart_mul`: the same factorization
  over the finite adeles.

## Implementation notes

Let `H` be the closure of `D¹(F) D¹(F_v)`. Since `Dˣ` is dense in `D(F_u)ˣ` for every place `u`, the
elements of `D(F_u)ˣ` lying in `H` form a normal subgroup.

If `D` is a division algebra, the first step is that every `x ∈ D¹(𝔸_F)` is a limit of conjugates of
elements of `H`. Local elements of reduced norm `1` are conjugate when their reduced traces agree
and are not `±2`. At each place the reduced traces of the elements of reduced norm `1` near `x` contain a
nonempty open set that avoids `±2`, so additive strong approximation supplies a `t ∈ F` lying in all
these sets, which by the Hasse-Minkowski theorem is the trace of an element of `D¹(F)`. As `Dˣ 𝔸_Fˣ \ D(𝔸_F)ˣ` is compact, the conjugates of `H` form a closed set, so `x` itself
is conjugate to an element of `H`. For `x` supported at one place, normality gives `x ∈ H`.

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
  have := isSimpleRing_of_j_sq_mul_discr_ne_zero (a := algebraMap F K a) (b := 0)
    (c := algebraMap F K b) (by simp [QuadraticAlgebra.discr_def])
  have hx : reducedTrace _ 0 _ (map (a : F) 0 (b : F) (algebraMap F K) rfl (map_zero _) rfl y) =
      algebraMap F K t := by rw [reducedTrace_map, hy]
  have hx1 : normForm _ 0 _ (map (a : F) 0 (b : F) (algebraMap F K) rfl (map_zero _) rfl y) = 1 := by
    rw [normForm_map, hy1, map_one]
  obtain ⟨g, hg⟩ := isConj_of_reducedTrace_eq_of_normForm_eq (hx.trans hz.symm) (hx1.trans hz1.symm)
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

/-- An element `t` of `F` is the reduced trace of a rational unit of reduced norm `1` if it is one
at every place other than a given split finite place. -/
private theorem exists_global_of_local {v₀ : HeightOneSpectrum (𝓞 F)} (h₀ : ¬IsRamifiedAt a b v₀)
    {t : F} (hinf : ∀ w : InfinitePlace F,
      ∃ x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)],
      reducedTrace _ 0 _ x = algebraMap F _ t ∧ normForm _ 0 _ x = 1)
    (hfin : ∀ v ≠ v₀, ∃ x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)],
      reducedTrace _ 0 _ x = algebraMap F _ t ∧ normForm _ 0 _ x = 1) :
    ∃ x : ℍ[F,(a : F),(b : F)]ˣ, reducedTrace _ 0 _ (x : ℍ[F,(a : F),(b : F)]) = t ∧
      normForm _ 0 _ (x : ℍ[F,(a : F),(b : F)]) = 1 := by
  suffices h : ∃ x : ℍ[F,(a : F),(b : F)], reducedTrace _ 0 _ x = t ∧ normForm _ 0 _ x = 1 by
    obtain ⟨x, ht, hn⟩ := h
    exact ⟨((isUnit_iff_normForm_isUnit _ _ _ x).2 (hn ▸ isUnit_one)).unit, ht, hn⟩
  refine (exists_reducedTrace_eq_normForm_eq_iff_forall _ _ _ _).2 ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [map_one]
    obtain rfl | hv := eq_or_ne v v₀
    · rw [isRamifiedAt_iff_isEmpty_algEquiv_matrix, not_isEmpty_iff] at h₀
      exact h₀.elim fun e ↦ exists_reducedTrace_eq_normForm_eq_of_algEquiv_matrix e _ _
    · exact hfin v hv
  · obtain ⟨x, hx, hx'⟩ := hinf w
    let f : w.val.Completion →+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal w.property
    have he (c : F) : f (algebraMap F w.val.Completion c) =
        InfinitePlace.embedding_of_isReal w.property c :=
      (InfinitePlace.Completion.ringEquivRealOfIsReal_apply ..).trans
        (InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap w.property c)
    refine ⟨map _ 0 _ f (he _) (map_zero _) (he _) x, ?_, ?_⟩
    · rw [reducedTrace_map, hx]
      exact he t
    · rw [normForm_map, hx', map_one]
      exact (map_one _).symm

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
      AdeleRing.exists_forall_algebraMap_mem_of_isOpen v₀ P Q hP hP' (fun v _ ↦ hQ v)
        (fun v _ ↦ hQ' v) <| by
    filter_upwards [hgood two_ne_zero, hgood a.ne_zero, hgood b.ne_zero, hBv] with v h2 ha hb h
      using hQi v ⟨h2, ha, hb, h⟩
  have ht4 : t ^ 2 ≠ 4 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact fun h ↦ (hPz w _ (htP w)).1 (by rw [← map_pow, h, map_ofNat])
  obtain ⟨y, hyt, hy1⟩ := exists_global_of_local h₀
    (fun w ↦ (hPz w _ (htP w)).2.imp fun _ h ↦ h.2)
    fun v hv ↦ (hQz v _ (htQ v hv)).imp fun _ h ↦ h.2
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
      Units.map (evalFinitePlace a b v₀).toMonoidHom G = 1 ∧
      (∀ w k, equivTuple _ _ _
        (Units.map (evalInfinitePlace a b w).toMonoidHom (G * y * G⁻¹)).val k ∈ A w k) ∧
      ∀ v ≠ v₀, ∀ k, equivTuple _ _ _
        (Units.map (evalFinitePlace a b v).toMonoidHom (G * y * G⁻¹)).val k ∈ B v k := by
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
  · rw [map_mul, map_mul, map_inv, hG w, Units.val_mul, Units.val_mul,
      coe_unitsMap_evalInfinitePlace]
    exact hg w k
  · rw [map_mul, map_mul, map_inv, hG' v, Units.val_mul, Units.val_mul,
      coe_unitsMap_evalFinitePlace]
    exact hh v hv k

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
  let yv := Units.map (evalFinitePlace a b v₀).toMonoidHom (adelicUnitEmbedding a b y)
  let xv := Units.map (evalFinitePlace a b v₀).toMonoidHom x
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
    · have e : Units.map (evalFinitePlace a b v).toMonoidHom (G * (adelicUnitEmbedding a b y *
          Units.map (finitePlaceEmbedding a b v) (yv⁻¹ * xv)) * G⁻¹) = xv := by
        rw [map_mul, map_mul, map_mul _ (adelicUnitEmbedding a b y), map_inv, hG,
          unitsMap_evalFinitePlace_finitePlaceEmbedding, inv_one, mul_one, one_mul,
          mul_inv_cancel_left]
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

/-- If a closed subgroup contains the local points of reduced norm `1` at every place, then it
contains every adelic unit of reduced norm `1`. -/
private theorem ker_le_of_places {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : IsClosed (H : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ))
    (hinf : ∀ w : InfinitePlace F, (Units.map (normFormMonoidHom (algebraMap F w.Completion a) 0
      (algebraMap F w.Completion b))).ker ≤ H.comap (Units.map (infinitePlaceEmbedding a b w)))
    (hfin : ∀ v : HeightOneSpectrum (𝓞 F), (Units.map (normFormMonoidHom
      (algebraMap F (v.adicCompletion F) a) 0 (algebraMap F (v.adicCompletion F) b))).ker ≤
        H.comap (Units.map (finitePlaceEmbedding a b v))) :
    (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker ≤ H := by
  intro x hx
  have hx := normForm_eq_one_iff_forall_evalPlace.1
    ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hx)
  refine (AdeleRing.orthogonalIdempotents_placeIdempotent F).mem_of_forall_unitsMap_cut_mem
    (AdeleRing.hasSum_placeIdempotent F) hH fun i ↦ ?_
  rcases i with w | v
  · rw [← unitsMap_infinitePlaceEmbedding_evalInfinitePlace, ← Subgroup.mem_comap]
    refine hinf w ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_)
    rw [coe_unitsMap_evalInfinitePlace, hx.1 w]
  · rw [← unitsMap_finitePlaceEmbedding_evalFinitePlace, ← Subgroup.mem_comap]
    refine hfin v ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_)
    rw [coe_unitsMap_evalFinitePlace, hx.2 v]

omit [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]] in
/-- Let `E` be the component at a place with completion `L` and `J` the embedding of the local
points. The local points lying in a closed subgroup normalized by the rational units form a normal
subgroup, since the rational units are dense in the local ones. -/
private theorem normal_comap_of_denseRange_algebraMap {L : Type*} [Field L] [TopologicalSpace L]
    [IsTopologicalDivisionRing L] [Algebra F L] (hL : DenseRange (algebraMap F L))
    {E : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+* ℍ[L,algebraMap F L a,algebraMap F L b]}
    {J : ℍ[L,algebraMap F L a,algebraMap F L b] →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    (hE : ∀ γ, Units.map E.toMonoidHom (adelicUnitEmbedding a b γ) = Units.map (map (a : F) 0
      (b : F) (algebraMap F L) rfl (map_zero _) rfl).toMonoidHom γ)
    (hJ : ∀ [TopologicalSpace ℍ[L,algebraMap F L a,algebraMap F L b]]
      [IsModuleTopology L ℍ[L,algebraMap F L a,algebraMap F L b]], Continuous J)
    (hEJ : ∀ g d, g * Units.map J d * g⁻¹ =
      Units.map J (Units.map E.toMonoidHom g * d * (Units.map E.toMonoidHom g)⁻¹))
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
      Units.map J (Units.map E.toMonoidHom g * d * (Units.map E.toMonoidHom g)⁻¹))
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
  exact ker_le_of_places hcl
    (fun w ↦ ker_le_comap_of_forall_exists_conj_mem (mul_unitsMap_infinitePlaceEmbedding_mul_inv w)
      normForm_infinitePlaceEmbedding_eq_one
      (normal_comap_infinite hcl (le_sup_left.trans hn) w) hconj)
    fun v ↦ ker_le_comap_of_forall_exists_conj_mem (mul_unitsMap_finitePlaceEmbedding_mul_inv v)
      normForm_finitePlaceEmbedding_eq_one (normal_comap_finite hcl (le_sup_left.trans hn) v) hconj

/-! ### Split algebras -/

omit [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]] in
/-- Cutting the adelic unipotent `1 + t n` at the place `i` gives `1 + (e t) n`, where `e` is the
idempotent at `i`. -/
private theorem unitsMap_cut_oneAddSMul (i : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F))
    {n : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]} (hn : n * n = 0) (t : 𝔸[F]) :
    Units.map ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem i).cut
        (Units.oneAddSMul 𝔸[F] hn (.ofAdd t)) =
      Units.oneAddSMul 𝔸[F] hn (.ofAdd (AdeleRing.placeIdempotent F i * t)) := by
  ext1
  simp only [Units.coe_map, Units.coe_oneAddSMul, IsIdempotentElem.cut_apply, toAdd_ofAdd]
  module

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
    (Subgroup.mem_sup_right ⟨Units.map (evalFinitePlace a b v₀).toMonoidHom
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
    rw [unitsMap_finitePlaceEmbedding_evalFinitePlace, unitsMap_cut_oneAddSMul, hs']

omit [NumberField F] in
/-- A normal subgroup of the unit group of `ℍ[K,a,b]` containing `1 + n` for a nonzero element `n`
of `ℍ[F,a,b]` of square zero contains the units of reduced norm `1`. -/
private theorem ker_le_of_mem {K : Type*} [Field K] [CharZero K] [Algebra F K]
    {n : ℍ[F,(a : F),(b : F)]} (hn0 : n ≠ 0)
    (hnt : reducedTrace _ 0 _ n = 0) (hnn : normForm _ 0 _ n = 0)
    {S : Subgroup ℍ[K,algebraMap F K a,algebraMap F K b]ˣ} [S.Normal]
    {u : ℍ[K,algebraMap F K a,algebraMap F K b]ˣ} (hu : u ∈ S)
    (hun : u.val = 1 + map (a : F) 0 (b : F) (algebraMap F K) rfl (map_zero _) rfl n) :
    (Units.map (normFormMonoidHom (algebraMap F K a) 0 (algebraMap F K b))).ker ≤ S := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  -- By definition `a'` and `b'` have the values `algebraMap F K a` and `algebraMap F K b`, so the
  -- lemmas on `ℍ[K,a',b']` below apply to `ℍ[K,algebraMap F K a,algebraMap F K b]`.
  let a' : Kˣ := Units.map (algebraMap F K : F →* K) a
  let b' : Kˣ := Units.map (algebraMap F K : F →* K) b
  set n' := map (a : F) 0 (b : F) (algebraMap F K) rfl (map_zero _) rfl n
  have hn' : n' ≠ 0 := (map_ne_zero_iff _ ((map_injective_iff _ _ _ (algebraMap F K) rfl
    (map_zero _) rfl).2 (algebraMap F K).injective)).2 hn0
  have ht : reducedTrace _ 0 _ n' = 0 := (reducedTrace_map ..).trans (by rw [hnt, map_zero])
  have hN : normForm _ 0 _ n' = 0 := (normForm_map ..).trans (by rw [hnn, map_zero])
  rcases forall_isUnit_or_nonempty_algEquiv_matrix a' b' with hD | ⟨⟨e⟩⟩
  · exact absurd hN ((isUnit_iff_normForm_isUnit _ _ _ _).1 (hD n' hn')).ne_zero
  · let e : ℍ[K,algebraMap F K a,algebraMap F K b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K := e
    refine ker_units_map_normFormMonoidHom_le_of_normal (N := S) e two_ne_zero
      (by norm_num) fun h ↦ hn' ?_
    -- a central unit is a scalar, and `1 + n'` is one only if `n' = 0`
    obtain ⟨r, hr⟩ := (center_units_eq_range_unitsMap_algebraMap a' b'
      (IsRegular.of_ne_zero two_ne_zero).left).le (h hu)
    have hr : (r : ℍ[K,algebraMap F K a,algebraMap F K b]) = 1 + n' :=
      (congrArg Units.val hr).trans hun
    have h1 := congrArg (reducedTrace _ 0 _) hr
    rw [reducedTrace_coe, map_add, ht, reducedTrace_one, add_zero] at h1
    rw [mul_left_cancel₀ two_ne_zero (h1.trans (mul_one 2).symm), coe_one] at hr
    exact left_eq_add.1 hr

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
    (hJE : ∀ x, Units.map J (Units.map E.toMonoidHom x) =
      Units.map ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem i).cut x)
    {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : (H.comap (Units.map J)).Normal)
    {n : ℍ[F,(a : F),(b : F)]} (hn0 : n ≠ 0) (hnt : reducedTrace _ 0 _ n = 0)
    (hnn : normForm _ 0 _ n = 0)
    (hN : map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n *
      map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl n = 0)
    (h : ∀ t : 𝔸[F], Units.oneAddSMul 𝔸[F] hN (.ofAdd t) ∈ H) :
    (Units.map (normFormMonoidHom (algebraMap F L a) 0 (algebraMap F L b))).ker ≤
      H.comap (Units.map J) := by
  refine ker_le_of_mem hn0 hnt hnn
    (u := Units.map E.toMonoidHom (Units.oneAddSMul 𝔸[F] hN (.ofAdd 1))) ?_ (by simp [hE])
  rw [Subgroup.mem_comap, hJE, unitsMap_cut_oneAddSMul]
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
  exact ker_le_of_places hcl
    (fun w ↦ ker_le_comap_of_oneAddSMul_mem (evalInfinitePlace_map w)
      (unitsMap_infinitePlaceEmbedding_evalInfinitePlace w) (normal_comap_infinite hcl hr w)
      hn0 hnt hnn hN hmem)
    fun v ↦ ker_le_comap_of_oneAddSMul_mem (evalFinitePlace_map v)
      (unitsMap_finitePlaceEmbedding_evalFinitePlace v) (normal_comap_finite hcl hr v)
      hn0 hnt hnn hN hmem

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
  rcases forall_isUnit_or_nonempty_algEquiv_matrix a b with hD | ⟨⟨e⟩⟩
  · have : IsDomain ℍ[F,(a : F),(b : F)] := by
      rw [isDomain_iff_anisotropic_normForm, anisotropic_normForm_iff]
      exact hD
    exact ker_le_of_isDomain hv
  · exact ker_le_of_algEquiv_matrix e v

/-- **Strong approximation as a factorization.** If `D = ℍ[F,a,b]` splits at the finite place `v`
and `U` is a neighbourhood of `1` in the group `D¹(𝔸_F)`, then `D¹(𝔸_F) = D¹(F) D¹(F_v) U`. -/
theorem exists_eq_adelicUnitEmbedding_mul_finitePlaceEmbedding_mul
    {v : HeightOneSpectrum (𝓞 F)} (hv : ¬IsRamifiedAt a b v)
    {U : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hU : U ∈ 𝓝[(Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker]
      1) {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hx : normForm _ 0 _ (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) = 1) :
    ∃ γ : ℍ[F,(a : F),(b : F)]ˣ, normForm _ 0 _ (γ : ℍ[F,(a : F),(b : F)]) = 1 ∧
      ∃ d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ,
        normForm _ 0 _ d.val = 1 ∧
        ∃ u ∈ U, x = adelicUnitEmbedding a b γ * Units.map (finitePlaceEmbedding a b v) d * u := by
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)
  have hx := (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 hx
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  have hx' : x ∈ closure (normOneRationalSplit a b v : Set _) := by
    rw [← Subgroup.topologicalClosure_coe, topologicalClosure_map_ker_sup_map_ker_eq_ker hv]
    exact hx
  have hV' : (fun y ↦ y⁻¹ * x) ⁻¹' V ∈ 𝓝 x :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hV)
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 hx' _ hV'
  have hyk := mul_mem (inv_mem (normOneRationalSplit_le v hy)) hx
  obtain ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hy
  exact ⟨γ, (mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hγ, d,
    (mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hd, _, hVU ⟨hyV, hyk⟩,
    (mul_inv_cancel_left _ _).symm⟩

variable
  [TopologicalSpace ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
  [IsModuleTopology (FiniteAdeleRing (𝓞 F) F)
    ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]

omit [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]] in
/-- **Strong approximation over the finite adeles.** If `D = ℍ[F,a,b]` splits at the finite place
`v` and `U` is a neighbourhood of `1` in `D¹(𝔸_{F,f})`, for instance an open subgroup, then
`D¹(𝔸_{F,f}) = D¹(F) D¹(F_v) U`. The first two factors are the finite parts of the adelic ones. -/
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
        ∃ u ∈ U, x = Units.map (finitePart a b).toMonoidHom
          (adelicUnitEmbedding a b γ * Units.map (finitePlaceEmbedding a b v) d) * u := by
  let : TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] := moduleTopology 𝔸[F] _
  have : IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] := ⟨rfl⟩
  obtain ⟨x, rfl, hx'⟩ := exists_unitsMap_finitePart_eq hx
  have hπ : Tendsto (Units.map (finitePart a b).toMonoidHom)
      (𝓝[(Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker] 1)
      (𝓝[(Units.map (normFormMonoidHom (algebraMap F (FiniteAdeleRing (𝓞 F) F) a) 0
        (algebraMap F (FiniteAdeleRing (𝓞 F) F) b))).ker] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((Units.continuous_map continuous_finitePart).tendsto' 1 1
      (map_one _)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine (mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_
    rw [coe_unitsMap_finitePart, normForm_finitePart,
      (mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hy, Prod.snd_one]
  obtain ⟨γ, hγ, d, hd, u, hu, rfl⟩ :=
    exists_eq_adelicUnitEmbedding_mul_finitePlaceEmbedding_mul hv (hπ hU) hx'
  exact ⟨γ, hγ, d, hd, _, hu, map_mul ..⟩

end StrongApproximation

end TauCeti.QuaternionAlgebra
