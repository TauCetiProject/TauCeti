/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Decomposition
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic

/-!
# Splitting off finitely many places from adelic points

Let `R` be a Dedekind domain with fraction field `K`, let `H` be a bialgebra over `K`, the
coordinate ring of `G = Spec H` when `H` is a commutative Hopf algebra, and let `S` be a set of
height one primes of `R`. This file defines the points of `G` away from `S`,

* `TauCeti.AdelicPoints.FiniteAwayPoints R K H S`, the points `G(𝔸_{K,f}^S)` over the finite
  adele ring away from `S`;
* `TauCeti.AdelicPoints.AwayPoints R K H S`, the points `G(𝔸_K^S)` over the adele ring away from
  `S`, `𝔸_K^S = K_∞ × 𝔸_{K,f}^S`,

with their rational diagonals and the projections forgetting the components at `S`. For a finite
set `S`, the splittings of the coefficient rings
`IsDedekindDomain.FiniteAdeleRing.awayEquiv` and `NumberField.AdeleRing.awayEquiv` give the
isomorphisms of topological groups

* `G(𝔸_{K,f}) ≃ (∏_{v ∈ S} G(K_v)) × G(𝔸_{K,f}^S)`, and
* `G(𝔸_K) ≃ G(K_S) × G(𝔸_K^S)` with `G(K_S) = ∏_{v ∈ S} G(K_v)`,

sending a point to its components at the places of `S` and its projection away from `S`. The
rational diagonal of `G(K)` goes to the pair of diagonals. Splitting off no places retains the
original group: for `S = ∅` the projections away from `S` are bijective.

The places in `S` are finite places; the splitting `G(𝔸_K) ≃ G(K_∞) × G(𝔸_{K,f})` at the infinite
places is `TauCeti.AdelicPoints.prodContinuousMulEquiv`.

## Main declarations

* `TauCeti.AdelicPoints.FiniteAwayPoints`, `TauCeti.AdelicPoints.AwayPoints`.
* `TauCeti.AdelicPoints.finiteAwayProjection`, `TauCeti.AdelicPoints.awayProjection`: forgetting
  the components at `S`.
* `TauCeti.AdelicPoints.finiteAwayDiagonal`, `TauCeti.AdelicPoints.awayDiagonal`: the rational
  diagonals away from `S`.
* `TauCeti.AdelicPoints.finiteAwayDiagonal_mapDomain`: the rational diagonal away from `S` is
  natural in the group.
* `TauCeti.AdelicPoints.finiteAwayContinuousMulEquiv`:
  `G(𝔸_{K,f}) ≃ₜ* (∏_{v ∈ S} G(K_v)) × G(𝔸_{K,f}^S)`.
* `TauCeti.AdelicPoints.awayContinuousMulEquiv`: `G(𝔸_K) ≃ₜ* (∏_{v ∈ S} G(K_v)) × G(𝔸_K^S)`.
* `TauCeti.AdelicPoints.finiteAwayContinuousMulEquiv_finiteDiagonal`,
  `TauCeti.AdelicPoints.awayContinuousMulEquiv_diagonal`: the rational diagonal goes to the pair
  of diagonals.
* `TauCeti.AdelicPoints.isOpenQuotientMap_finiteAwayProjection`: for every `S`, finite or not, the
  projection `G(𝔸_{K,f}) → G(𝔸_{K,f}^S)` is an open quotient map.
* `TauCeti.AdelicPoints.finiteLocalProjection_surjective`: every point of `G(K_v)` is the component
  at `v` of a finite adelic point. By
  `TauCeti.AdelicPoints.exists_finiteLocalProjection_eq_and_forall_ne` that point can be chosen
  trivial at the other places.
* `TauCeti.AdelicPoints.tendsto_cofinite_nhds_one`,
  `TauCeti.AdelicPoints.eventually_forall_mem_of_mem_nhds_one`: points supported at one place `v`
  and integral there tend to `1` as `v` leaves every finite set. Hence, at almost all places `v`, a
  neighbourhood of `1` in `G(𝔸_{K,f})` contains the points supported at `v` whose component at `v`
  lies in a given set `P_v`, if every `h ∈ H` is integral on `P_v` for almost all `v`.
* `TauCeti.AdelicPoints.finiteAwayProjection_empty_bijective`,
  `TauCeti.AdelicPoints.awayProjection_empty_bijective`: splitting off no places.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.2, p. 7.
-/

public section
noncomputable section

open Filter IsDedekindDomain HeightOneSpectrum NumberField Topology WithConv

namespace TauCeti.AdelicPoints

variable (R K H : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [Bialgebra K H] (S : Set (HeightOneSpectrum R))

/-- The points `G(𝔸_{K,f}^S)` of `G = Spec H` over the finite adele ring away from `S`, with the
convolution product and the point topology. -/
abbrev FiniteAwayPoints := WithConv (H →ₐ[K] FiniteAdeleRing.Away R K S)

/-- The points `G(𝔸_K^S)` of `G = Spec H` over the adele ring away from `S`,
`𝔸_K^S = K_∞ × 𝔸_{K,f}^S`, with the convolution product and the point topology. -/
abbrev AwayPoints := WithConv (H →ₐ[K] InfiniteAdeleRing K × FiniteAdeleRing.Away R K S)

/-- The rational diagonal `G(K) → G(𝔸_{K,f}^S)`. -/
def finiteAwayDiagonal : WithConv (H →ₐ[K] K) →* FiniteAwayPoints R K H S :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The rational diagonal `G(K) → G(𝔸_K^S)`. -/
def awayDiagonal : WithConv (H →ₐ[K] K) →* AwayPoints R K H S :=
  AlgHom.mapValue (Algebra.ofId K _)

/-- The projection `G(𝔸_{K,f}) → G(𝔸_{K,f}^S)` forgetting the components at `S`. -/
def finiteAwayProjection : FiniteAdelicPoints R K H →* FiniteAwayPoints R K H S :=
  AlgHom.mapValue (FiniteAdeleRing.restrictAway K S).toAlgHom

/-- The projection `G(𝔸_K) → G(𝔸_K^S)` forgetting the components at `S`: the infinite component
is kept and the finite component is projected away from `S`. -/
def awayProjection : AdelicPoints R K H →* AwayPoints R K H S :=
  AlgHom.mapValue <| (AlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing R K)).prod <|
    (FiniteAdeleRing.restrictAway K S).toAlgHom.comp
      (AlgHom.snd K (InfiniteAdeleRing K) (FiniteAdeleRing R K))

variable {R K H S}

@[simp]
theorem finiteAwayDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    finiteAwayDiagonal R K H S g h = algebraMap K (FiniteAdeleRing.Away R K S) (g h) := by
  simp [finiteAwayDiagonal]

/-- The rational diagonal away from `S` is natural in the group. -/
theorem finiteAwayDiagonal_mapDomain {H' : Type*} [Semiring H'] [Bialgebra K H'] (φ : H' →ₐc[K] H)
    (g : WithConv (H →ₐ[K] K)) :
    finiteAwayDiagonal R K H' S (BialgHom.mapDomain φ g) =
      BialgHom.mapDomain φ (finiteAwayDiagonal R K H S g) := by
  ext h
  simp

/-- The preimage in `G(K)` of the rational points of `G'` in a subgroup `W` of the points over the
finite adeles away from `S`, under a homomorphism `G → G'`, consists of the rational points of `G`
in the preimage of `W`. -/
theorem comap_mapDomain_comap_finiteAwayDiagonal {A A' : Type*} [CommRing A] [HopfAlgebra K A]
    [CommRing A'] [HopfAlgebra K A'] (φ : A' →ₐc[K] A) (W : Subgroup (FiniteAwayPoints R K A' S)) :
    (W.comap (finiteAwayDiagonal R K A' S)).comap (BialgHom.mapDomain (A := K) φ) =
      (W.comap (BialgHom.mapDomain φ)).comap (finiteAwayDiagonal R K A S) := by
  ext g
  simp only [Subgroup.mem_comap, finiteAwayDiagonal_mapDomain]

@[simp]
theorem awayDiagonal_apply_apply (g : WithConv (H →ₐ[K] K)) (h : H) :
    awayDiagonal R K H S g h =
      algebraMap K (InfiniteAdeleRing K × FiniteAdeleRing.Away R K S) (g h) := by
  simp [awayDiagonal]

@[simp]
theorem finiteAwayProjection_apply_apply (x : FiniteAdelicPoints R K H) (h : H) :
    (finiteAwayProjection R K H S x).ofConv h = FiniteAdeleRing.restrictAway K S (x.ofConv h) := by
  simp [finiteAwayProjection]

@[simp]
theorem awayProjection_apply_apply (x : AdelicPoints R K H) (h : H) :
    (awayProjection R K H S x).ofConv h =
      ((x.ofConv h).1, FiniteAdeleRing.restrictAway K S (x.ofConv h).2) := by
  simp only [awayProjection, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.prod_apply, ContinuousAlgHom.coe_coe]
  rw [AlgHom.fst_apply, AlgHom.snd_apply]

@[fun_prop]
theorem continuous_finiteAwayProjection : Continuous (finiteAwayProjection R K H S) :=
  AlgHom.continuous_mapValue (FiniteAdeleRing.restrictAway K S).cont

@[fun_prop]
theorem continuous_awayProjection : Continuous (awayProjection R K H S) :=
  AlgHom.continuous_mapValue <| continuous_fst.prodMk <|
    (FiniteAdeleRing.restrictAway K S).cont.comp continuous_snd

/-- The projection away from `S` of the finite diagonal image of a rational point is its diagonal
image away from `S`. -/
@[simp]
theorem finiteAwayProjection_finiteDiagonal (g : WithConv (H →ₐ[K] K)) :
    finiteAwayProjection R K H S (finiteDiagonal R K H g) = finiteAwayDiagonal R K H S g := by
  ext h
  simp

/-- The projection away from `S` of the diagonal image of a rational point is its diagonal image
away from `S`. -/
@[simp]
theorem awayProjection_diagonal (g : WithConv (H →ₐ[K] K)) :
    awayProjection R K H S (diagonal R K H g) = awayDiagonal R K H S g := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def, AlgHomClass.commutes]

/-! ### The splittings -/

variable (R K H) in
/-- For a finite set `S` of finite places, the splitting
`G(𝔸_{K,f}) ≃ₜ* (∏_{v ∈ S} G(K_v)) × G(𝔸_{K,f}^S)` of the finite adelic points, sending a point to
its components at the places of `S` and its projection away from `S`. -/
def finiteAwayContinuousMulEquiv (hS : S.Finite) :
    FiniteAdelicPoints R K H ≃ₜ* (∀ v : S, LocalPoints R K H v.val) × FiniteAwayPoints R K H S :=
  (FiniteAdeleRing.awayEquiv R K hS).mapValueContinuousMulEquiv.trans
    (PointTopology.piProdContinuousMulEquiv K H _ _)

variable (R K H) in
/-- For a finite set `S` of finite places, the splitting `G(𝔸_K) ≃ₜ* G(K_S) × G(𝔸_K^S)` of the
adelic points, with `G(K_S) = ∏_{v ∈ S} G(K_v)`, sending a point to its components at the places
of `S` and its projection away from `S`. -/
def awayContinuousMulEquiv (hS : S.Finite) :
    AdelicPoints R K H ≃ₜ* (∀ v : S, LocalPoints R K H v.val) × AwayPoints R K H S :=
  (AdeleRing.awayEquiv R K hS).mapValueContinuousMulEquiv.trans
    (PointTopology.piProdContinuousMulEquiv K H _ _)

variable (hS : S.Finite)

/-- The component at `v ∈ S` of the splitting of a finite adelic point is its local component. -/
@[simp]
theorem finiteAwayContinuousMulEquiv_apply_fst (x : FiniteAdelicPoints R K H) (v : S) :
    (finiteAwayContinuousMulEquiv R K H hS x).1 v = finiteLocalProjection R K H v.val x := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [finiteAwayContinuousMulEquiv]

/-- The component away from `S` of the splitting of a finite adelic point is its projection away
from `S`. -/
@[simp]
theorem finiteAwayContinuousMulEquiv_apply_snd (x : FiniteAdelicPoints R K H) :
    (finiteAwayContinuousMulEquiv R K H hS x).2 = finiteAwayProjection R K H S x := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [finiteAwayContinuousMulEquiv]

/-- The component at `v ∈ S` of the splitting of an adelic point is its local component `p_v`. -/
@[simp]
theorem awayContinuousMulEquiv_apply_fst (x : AdelicPoints R K H) (v : S) :
    (awayContinuousMulEquiv R K H hS x).1 v = localProjection R K H v.val x := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [awayContinuousMulEquiv]

/-- The component away from `S` of the splitting of an adelic point is its projection away from
`S`. -/
@[simp]
theorem awayContinuousMulEquiv_apply_snd (x : AdelicPoints R K H) :
    (awayContinuousMulEquiv R K H hS x).2 = awayProjection R K H S x := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [awayContinuousMulEquiv]

/-- At a place `v ∈ S`, the finite adelic point assembled from local points `p.1` and a point
`p.2` away from `S` has the local component of `p.1` at `v`. -/
@[simp]
theorem finiteAwayContinuousMulEquiv_symm_apply_apply_of_mem
    (p : (∀ v : S, LocalPoints R K H v.val) × FiniteAwayPoints R K H S) (h : H)
    (v : HeightOneSpectrum R) (hv : v ∈ S) :
    ((finiteAwayContinuousMulEquiv R K H hS).symm p).ofConv h v = (p.1 ⟨v, hv⟩).ofConv h := by
  simp [finiteAwayContinuousMulEquiv, hv]

/-- At a place `v ∉ S`, the finite adelic point assembled from local points `p.1` and a point
`p.2` away from `S` has the component of `p.2` at `v`. -/
@[simp]
theorem finiteAwayContinuousMulEquiv_symm_apply_apply_of_notMem
    (p : (∀ v : S, LocalPoints R K H v.val) × FiniteAwayPoints R K H S) (h : H)
    (v : HeightOneSpectrum R) (hv : v ∉ S) :
    ((finiteAwayContinuousMulEquiv R K H hS).symm p).ofConv h v = p.2.ofConv h ⟨v, hv⟩ := by
  simp [finiteAwayContinuousMulEquiv, hv]

/-- The adelic point assembled from local points `p.1` at the places of `S` and a point `p.2`
away from `S` has the infinite component of `p.2`, and as finite component the finite adele
assembled from the values of `p.1` and the finite component of `p.2`. -/
@[simp]
theorem awayContinuousMulEquiv_symm_apply_apply
    (p : (∀ v : S, LocalPoints R K H v.val) × AwayPoints R K H S) (h : H) :
    ((awayContinuousMulEquiv R K H hS).symm p).ofConv h =
      ((p.2.ofConv h).1,
        (FiniteAdeleRing.awayEquiv R K hS).symm (fun v ↦ (p.1 v).ofConv h, (p.2.ofConv h).2)) := by
  simp [awayContinuousMulEquiv]

/-- The splitting of the finite adelic points sends the finite diagonal image of a rational point
to the pair of its local images at the places of `S` and its diagonal image away from `S`. -/
theorem finiteAwayContinuousMulEquiv_finiteDiagonal (g : WithConv (H →ₐ[K] K)) :
    finiteAwayContinuousMulEquiv R K H hS (finiteDiagonal R K H g) =
      (fun v : S ↦ AlgHom.mapValue (Algebra.ofId K (v.val.adicCompletion K)) g,
        finiteAwayDiagonal R K H S g) := by
  ext v : 2 <;> simp

/-- The splitting of the adelic points sends the diagonal image of a rational point to the pair
of its local images at the places of `S` and its diagonal image away from `S`. -/
theorem awayContinuousMulEquiv_diagonal (g : WithConv (H →ₐ[K] K)) :
    awayContinuousMulEquiv R K H hS (diagonal R K H g) =
      (fun v : S ↦ AlgHom.mapValue (Algebra.ofId K (v.val.adicCompletion K)) g,
        awayDiagonal R K H S g) := by
  ext v : 2 <;> simp

/-! ### Finite adelic points supported at one place -/

/-- The projection `G(𝔸_{K,f}) → G(K_v)` is surjective. -/
theorem finiteLocalProjection_surjective (v : HeightOneSpectrum R) :
    Function.Surjective (finiteLocalProjection R K H v) := fun g ↦
  (exists_finiteLocalProjection_eq_and_forall_ne 1 v g).imp fun _ ↦ And.left

open scoped PointTopology in
/-- Finite adelic points `x_v`, one for each finite place `v`, with `x_v` supported at `v`, tend to
`1` as `v` leaves every finite set of places, if for every `h ∈ H` the value of `x_v` at `h` is
integral at `v` for almost all `v`. -/
theorem tendsto_cofinite_nhds_one {x : HeightOneSpectrum R → FiniteAdelicPoints R K H}
    (hx : ∀ v, ∀ w ≠ v, finiteLocalProjection R K H w (x v) = 1)
    (hint : ∀ h : H, ∀ᶠ v in cofinite,
      finiteLocalProjection R K H v (x v) h ∈ v.adicCompletionIntegers K) :
    Tendsto x cofinite (𝓝 1) := by
  classical
  refine ((PointTopology.isEmbedding_coeFn (k := K) (A := H) (R := FiniteAdeleRing R K)).comp
    PointTopology.isHomeomorph_ofConv.isEmbedding).isInducing.tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun h ↦ ?_)
  let a : FiniteAdeleRing R K := (1 : FiniteAdelicPoints R K H) h
  -- The value of `x_v` at `h` differs from the constant `a` at the place `v` only. For almost all
  -- `v` it is `a - 1 + b_v`, where `b_v` is the integer `d v` at `v` and `1` at the other places.
  let d (v : HeightOneSpectrum R) : v.adicCompletionIntegers K :=
    if hv : x v h v - a v + 1 ∈ v.adicCompletionIntegers K then ⟨_, hv⟩ else 1
  have ht : Tendsto (fun v ↦ a - 1 + FiniteAdeleRing.ofAdicCompletion K v (d v)) cofinite
      (𝓝 a) := by
    simpa using (FiniteAdeleRing.tendsto_ofAdicCompletion_cofinite
      fun v ↦ (d v).property).const_add (a - 1)
  refine ht.congr' ?_
  filter_upwards [hint h, a.cofinite_mem_adicCompletionIntegers] with v hv ha
  rw [finiteLocalProjection_apply_apply] at hv
  refine FiniteAdeleRing.ext K fun w ↦ ?_
  obtain rfl | hw := eq_or_ne w v
  · simp [d, add_mem (sub_mem hv ha) (one_mem _)]
  · have hxw : x v h w = a w := by
      rw [← finiteLocalProjection_apply_apply, hx v w hw, ← map_one (finiteLocalProjection R K H w),
        finiteLocalProjection_apply_apply]
    simp [hw, hxw]

/-- **Neighbourhoods of `1` contain the integral points supported at almost every place.** Let `P_v`
be a set of points of `G(K_v)` for every finite place `v`, such that every `h ∈ H` takes integral
values on `P_v` for almost all `v`. Then a neighbourhood `W` of `1` in `G(𝔸_{K,f})` contains, for
almost all `v`, every point supported at `v` whose component at `v` lies in `P_v`. -/
theorem eventually_forall_mem_of_mem_nhds_one {P : ∀ v, Set (LocalPoints R K H v)}
    (hP : ∀ h : H, ∀ᶠ v in cofinite,
      Set.MapsTo (fun g : LocalPoints R K H v ↦ g h) (P v) (v.adicCompletionIntegers K))
    {W : Set (FiniteAdelicPoints R K H)} (hW : W ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, ∀ x : FiniteAdelicPoints R K H,
      (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
        finiteLocalProjection R K H v x ∈ P v → x ∈ W := by
  -- Choose a counterexample `y v` at every place where there is one; these points tend to `1`.
  have h (v : HeightOneSpectrum R) : ∃ y : FiniteAdelicPoints R K H,
      (∀ w ≠ v, finiteLocalProjection R K H w y = 1) ∧
        (y = 1 ∨ finiteLocalProjection R K H v y ∈ P v) ∧
        (y ∈ W → ∀ x : FiniteAdelicPoints R K H, (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
          finiteLocalProjection R K H v x ∈ P v → x ∈ W) := by
    by_cases hv : ∀ x : FiniteAdelicPoints R K H, (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
        finiteLocalProjection R K H v x ∈ P v → x ∈ W
    · exact ⟨1, by simp, .inl rfl, fun _ ↦ hv⟩
    · push Not at hv
      obtain ⟨y, hy, hyP, hyW⟩ := hv
      exact ⟨y, hy, .inr hyP, fun h ↦ absurd h hyW⟩
  choose y hy hyP hyW using h
  refine ((tendsto_cofinite_nhds_one hy fun h ↦ ?_).eventually hW).mono hyW
  filter_upwards [hP h, ((1 : FiniteAdelicPoints R K H) h).cofinite_mem_adicCompletionIntegers]
    with v hv h1
  obtain h | h := hyP v
  · rwa [h, finiteLocalProjection_apply_apply]
  · exact hv h

/-! ### The projection away from a set of places -/

/-- The finite adelic point with the components of `x` at the places of `S` and the components of
`y` at the other places. -/
private def glue (x : FiniteAdelicPoints R K H) (y : FiniteAwayPoints R K H S) :
    FiniteAdelicPoints R K H :=
  toConv
    { toFun h := FiniteAdeleRing.glueAway (x.ofConv h) (y.ofConv h)
      map_one' := FiniteAdeleRing.ext K fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv]
      map_mul' a b := FiniteAdeleRing.ext K fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv]
      map_zero' := FiniteAdeleRing.ext K fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv]
      map_add' a b := FiniteAdeleRing.ext K fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv]
      commutes' c := FiniteAdeleRing.ext K fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv] }

private theorem ofConv_glue (x : FiniteAdelicPoints R K H) (y : FiniteAwayPoints R K H S) (h : H) :
    (glue x y).ofConv h = FiniteAdeleRing.glueAway (x.ofConv h) (y.ofConv h) :=
  rfl

/-- For every set `S` of finite places, the projection `G(𝔸_{K,f}) → G(𝔸_{K,f}^S)` is an open
quotient map. -/
theorem isOpenQuotientMap_finiteAwayProjection :
    IsOpenQuotientMap (finiteAwayProjection R K H S) := by
  have hglue (x : FiniteAdelicPoints R K H) (y : FiniteAwayPoints R K H S) :
      finiteAwayProjection R K H S (glue x y) = y := by
    refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
    rw [finiteAwayProjection_apply_apply, ofConv_glue, FiniteAdeleRing.restrictAway_glueAway]
  refine ⟨fun y ↦ ⟨glue 1 y, hglue 1 y⟩, continuous_finiteAwayProjection,
    IsOpenMap.of_sections fun x ↦ ⟨glue x, ?_, ?_, hglue x⟩⟩
  · exact (PointTopology.continuous_withConv_iff.2 fun h ↦
      (FiniteAdeleRing.continuous_glueAway (x.ofConv h)).comp
        (PointTopology.continuous_eval_ofConv h)).continuousAt
  · refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
    rw [ofConv_glue, finiteAwayProjection_apply_apply, FiniteAdeleRing.glueAway_restrictAway]

/-! ### Splitting off no places -/

/-- Splitting off no places retains the finite adelic points: the projection
`G(𝔸_{K,f}) → G(𝔸_{K,f}^∅)` is bijective. -/
theorem finiteAwayProjection_empty_bijective :
    Function.Bijective (finiteAwayProjection R K H ∅) := by
  let e := finiteAwayContinuousMulEquiv R K H Set.finite_empty
  refine ⟨fun x y hxy ↦ e.injective (Prod.ext (Subsingleton.elim _ _) ?_), fun z ↦
    ⟨e.symm (isEmptyElim, z), ?_⟩⟩
  · simpa [e] using hxy
  · rw [← finiteAwayContinuousMulEquiv_apply_snd Set.finite_empty,
      ContinuousMulEquiv.apply_symm_apply]

/-- Splitting off no places retains the adelic points: the projection `G(𝔸_K) → G(𝔸_K^∅)` is
bijective. -/
theorem awayProjection_empty_bijective : Function.Bijective (awayProjection R K H ∅) := by
  let e := awayContinuousMulEquiv R K H Set.finite_empty
  refine ⟨fun x y hxy ↦ e.injective (Prod.ext (Subsingleton.elim _ _) ?_), fun z ↦
    ⟨e.symm (isEmptyElim, z), ?_⟩⟩
  · simpa [e] using hxy
  · rw [← awayContinuousMulEquiv_apply_snd Set.finite_empty, ContinuousMulEquiv.apply_symm_apply]

end TauCeti.AdelicPoints
