/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Regular
public import TauCeti.RingTheory.Poisson.Conormal
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# The coisotropic locus of regular opers

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero with a principal
`sl₂` triple `(2ρ^∨, e, f)` and a nondegenerate invariant symmetric form `κ`. The functions of the
Drinfeld–Sokolov coordinates `q` of the opers on the punctured disc form the topological algebra
`TauCeti.LaurentCoordinateAlgebra ν K`, which carries the Drinfeld–Sokolov bracket
`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`. An oper is **regular**, that is, an oper on the
disc, when all its coordinates are power series. The functions vanishing on regular opers form the
ideal `TauCeti.LaurentCoordinateAlgebra.regularIdeal ν K`. This file proves that the regular opers
are a coisotropic subspace: this ideal is closed under the bracket
(`TauCeti.CurrentAlgebra.isCoisotropic_regularIdeal_drinfeldSokolovOperPoisson`). Hence its conormal
module `I ⧸ I ^ 2` is a Lie–Rinehart algebra over the functions on regular opers.

**Proof.** The regular connections, the `d + A dt` with `A` a power series, are coisotropic for the
affine Poisson bracket, by the formula for the bracket of the coordinates. This holds for every Lie
algebra. Let `J` be the ideal of the level set `d + (f + 𝔟((t))) dt` of the Drinfeld–Sokolov
reduction, and `R` the ideal of regular connections. A function lies in `J ⊔ R` exactly when it
vanishes at the regular connections in the level set. The normal form of such a connection is
regular, because it can be computed over the power series. So a function in the normalizer of `J`
restricts to a function vanishing on regular opers exactly when it lies in `J ⊔ R`. Since `J` and
`R` are coisotropic, the functions in the normalizer which lie in `J ⊔ R` are closed under the
bracket (`TauCeti.PoissonBracket.IsCoisotropic.apply_mem_sup`).

The ideal of regular opers is not a Poisson ideal in general; for `PGL₂` and its explicit bracket
see `TauCeti.ProjectiveGeneralLinear.exists_completedOperPoisson_notMem_regularIdeal`.

## Main definitions

* `TauCeti.CurrentAlgebra.DrinfeldSokolovConormal`: the conormal Lie–Rinehart algebra of regular
  opers.

## Main results

* `TauCeti.CurrentAlgebra.isCoisotropic_regularIdeal_affinePoisson`: regular connections are
  coisotropic.
* `TauCeti.CurrentAlgebra.mem_levelIdeal_sup_regularIdeal_iff`: the functions vanishing at the
  regular connections in a level set.
* `TauCeti.CurrentAlgebra.restrictSlice_mem_regularIdeal_iff`: the invariant functions whose
  restriction to the slice vanishes on regular opers.
* `TauCeti.CurrentAlgebra.isCoisotropic_regularIdeal_drinfeldSokolovOperPoisson`: regular opers are
  coisotropic.
* `TauCeti.CurrentAlgebra.toConormal_restrictSlice_lie_toConormal_restrictSlice` and
  `TauCeti.CurrentAlgebra.toConormal_restrictSlice_lie_mk_restrictSlice`: the bracket and the action
  of the conormal vectors, in terms of invariant functions on connections.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.4: Lemma 4.4.1 for the coisotropy of regular opers.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.3.
-/

public section

noncomputable section

open Module
open scoped TensorProduct LaurentSeries PowerSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-! ### Regular connections -/

section RegularConnections

variable {ι k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (b : Basis ι k L)
  {κ : LinearMap.BilinForm k L}

/-- Functions in the ideal of regular tuples vanish at the connections `d + A dt` on the disc, for
which `A` has order at least `0`. -/
theorem evalConnection_eq_zero_of_mem_regularIdeal {A : currentAlgebra k L}
    (hA : A ∈ orderSubmodule k L 0) {g : LaurentCoordinateAlgebra ι k}
    (hg : g ∈ regularIdeal ι k) : evalConnection b κ A g = 0 := by
  have h := isPoleBound_connectionCoordinates b κ (N := 0) (by simpa using hA)
  rw [evalConnection_eq_eval b κ rfl ⟨0, h⟩]
  exact eval_eq_zero_of_proj_eq_zero _ h (mem_regularIdeal_iff.1 hg)

/-- **Regular connections are coisotropic**: the bracket of two functions vanishing at the
connections on the disc vanishes at the connections on the disc. -/
theorem isCoisotropic_regularIdeal_affinePoisson (hκ : κ.lieInvariant L) (hκs : κ.IsSymm) :
    (affinePoisson b hκ hκs).IsCoisotropic (regularIdeal ι k) := by
  rw [← closure_span_coord_eq_regularIdeal, PoissonBracket.isCoisotropic_closure_span_iff _
    fun f ↦ (continuous_affinePoisson b hκ hκs).comp (.prodMk_right f),
    closure_span_coord_eq_regularIdeal]
  rintro _ ⟨⟨i, j⟩, hj, rfl⟩ _ ⟨⟨i', j'⟩, hj', rfl⟩
  rw [Set.mem_ofPred_eq] at hj hj'
  have hmem : (HahnSeries.single (-2 - j - j') 1 : k⸨X⸩) ⊗ₜ[k] ⁅b i, b i'⁆ ∈
      orderSubmodule k L (0 : ℕ) := single_tmul_mem_orderSubmodule k L (by push_cast; omega) 1 _
  rw [mem_regularIdeal_iff, affinePoisson_coord_coord, map_add, proj_hamiltonian_eq_zero b hmem,
    zero_add]
  -- The cocycle vanishes, since `j + j' = -2` only for `j = j' = -1`.
  split_ifs with h
  · obtain rfl : j' = -1 := by omega
    simp
  · simp

/-- If a coefficient of `A₀` in a negative degree pairs with an element of `𝔫` to a unit, then the
ideal of the level set through `d + A₀ dt` and the ideal of regular connections generate the whole
algebra. -/
theorem levelIdeal_sup_regularIdeal_eq_top {𝔫 : LieSubalgebra k L} {A₀ : currentAlgebra k L} {n : ℤ}
    (hn : n < 0) {x : L} (hx : x ∈ 𝔫) (hu : IsUnit (κ (coeff k L n A₀) x)) :
    levelIdeal b κ 𝔫 A₀ ⊔ regularIdeal ι k = ⊤ := by
  let y : currentAlgebra k L := HahnSeries.single (-1 - n) 1 ⊗ₜ x
  have hy : hamiltonian b y ∈ regularIdeal ι k := mem_regularIdeal_iff.2 <|
    proj_hamiltonian_eq_zero b (single_tmul_mem_orderSubmodule k L (by push_cast; omega) 1 x)
  -- The constraint function of `y` is a unit constant modulo the ideal of regular connections.
  have hΦ : constraint b κ A₀ y ∈ levelIdeal b κ 𝔫 A₀ :=
    constraint_mem_levelIdeal b (LieSubalgebra.tmul_mem_baseChange _ hx)
  have hc := sub_mem (Ideal.mem_sup_right hy) (Ideal.mem_sup_left hΦ)
  rw [constraint_apply, sub_sub_cancel, residueProductPairing_single_tmul_right, one_mul,
    sub_sub_cancel] at hc
  exact Ideal.eq_top_of_isUnit_mem _ hc (hu.map _)

end RegularConnections

/-! ### Regular connections in a level set -/

section LevelSet

variable {ι K L : Type*} [Field K] [Infinite K] [LieRing L] [LieAlgebra K L] (b : Basis ι K L)
  {κ : LinearMap.BilinForm K L} {𝔫 : LieSubalgebra K L} {A₀ : currentAlgebra K L}

/-- **The functions vanishing at the regular connections in a level set.** Let `K` be an infinite
field and let `κ` identify `L` with its dual. A function vanishes at every connection on the disc in
the level set through `d + A₀ dt` exactly when it is the sum of a function in the ideal of the level
set and a function in the ideal of regular connections. If the level set contains no connection on
the disc, then the sum of the two ideals is the whole algebra. The hypothesis on `κ` forces `L` to
be finite-dimensional. -/
theorem mem_levelIdeal_sup_regularIdeal_iff (hκb : Function.Bijective κ)
    {g : LaurentCoordinateAlgebra ι K} :
    g ∈ levelIdeal b κ 𝔫 A₀ ⊔ regularIdeal ι K ↔
      ∀ A ∈ levelSet κ 𝔫 A₀, A ∈ orderSubmodule K L 0 → evalConnection b κ A g = 0 := by
  refine ⟨fun hg A hA hA' ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hg
    rw [map_add, evalConnection_eq_zero_of_mem_levelIdeal b hA hu,
      evalConnection_eq_zero_of_mem_regularIdeal b hA' hv, add_zero]
  by_cases hA₀ : ∀ n < 0, ∀ x ∈ 𝔫, κ (coeff K L n A₀) x = 0
  swap
  · push Not at hA₀
    obtain ⟨n, hn, x, hx, hne⟩ := hA₀
    exact levelIdeal_sup_regularIdeal_eq_top b hn hx hne.isUnit ▸ Submodule.mem_top
  -- Modulo the ideal of regular connections, `g` is a polynomial `g'` in the `q_(i,j)`, `j ≥ 0`.
  suffices h : stageLift 0 (proj 0 g) ∈ levelIdeal b κ 𝔫 A₀ by
    simpa using Submodule.add_mem_sup h (sub_stageLift_proj_mem_regularIdeal g)
  refine (mem_levelIdeal_iff_forall_evalConnection_eq_zero b hκb).2 fun A hA ↦ ?_
  -- The value of `g'` at `A` is the value of `g` at the part `A'` of `A` of nonnegative order.
  let A' := A - ofLoop K L (trunc K L 0 A)
  have hA' : A' ∈ orderSubmodule K L 0 := sub_ofLoop_trunc_mem_orderSubmodule K L 0 A
  have hcoeff {n : ℤ} (hn : 0 ≤ n) : coeff K L n A' = coeff K L n A := by
    simp [A', coeff_ofLoop, toFinsupp_trunc, hn.not_gt]
  have heval : evalConnection b κ A' =
      (evalConnection b κ A).comp ((stageLift 0).comp (proj 0)) := by
    refine algHom_ext_of_proj_eq_zero (N := 0)
      (fun x hx ↦ evalConnection_eq_zero_of_mem_regularIdeal b hA' (mem_regularIdeal_iff.2 hx))
      (fun x hx ↦ by simp [hx]) fun i j ↦ ?_
    rcases lt_or_ge j 0 with hj | hj
    · rw [evalConnection_eq_zero_of_mem_regularIdeal b hA' (coord_mem_regularIdeal i hj),
        AlgHom.comp_apply, AlgHom.comp_apply, proj_coord_of_lt i (by simpa using hj), map_zero,
        map_zero]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, proj_coord_of_le i (by simpa using hj),
        stageLift_X, evalConnection_coord, evalConnection_coord, coeff_connectionCoordinates,
        coeff_connectionCoordinates, hcoeff hj]
  have h := hg A' (mem_levelSet_iff_forall_coeff.2 fun n x hx ↦ ?_) hA'
  · simpa [heval] using h
  · rcases lt_or_ge n 0 with hn | hn
    · rw [map_sub, coeff_eq_zero_of_mem_orderSubmodule K L hA' hn, zero_sub, map_neg,
        LinearMap.neg_apply, hA₀ n hn x hx, neg_zero]
    · rw [map_sub, hcoeff hn, ← map_sub]
      exact mem_levelSet_iff_forall_coeff.1 hA n x hx

end LevelSet

/-! ### Regular connections and the slice -/

section Slice

/-- Functions vanishing on regular connections restrict to functions vanishing on the regular tuples
of the slice `d + (f + ∑ j, q j ⊗ p j) dt`. -/
theorem restrictSlice_mem_regularIdeal {ι ν K 𝔤 : Type*} [CommRing K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] [Fintype ν] (c : Basis ι K 𝔤) (κ : LinearMap.BilinForm K 𝔤) (f : 𝔤)
    (p : ν → 𝔤) {g : LaurentCoordinateAlgebra ι K} (hg : g ∈ regularIdeal ι K) :
    restrictSlice c κ f p g ∈ regularIdeal ν K := by
  -- The preimage of the ideal is closed, so it suffices to consider the coordinates.
  have hc : IsClosed (((regularIdeal ν K).comap (restrictSlice c κ f p) :
      Ideal (LaurentCoordinateAlgebra ι K)) : Set (LaurentCoordinateAlgebra ι K)) :=
    (isClosed_regularIdeal ν K).preimage (continuous_restrictSlice c κ f p)
  rw [← closure_span_coord_eq_regularIdeal] at hg
  refine (Ideal.closure_le_iff hc).2 (Ideal.span_le.2 ?_) hg
  rintro _ ⟨⟨i, j⟩, hj, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
  rw [restrictSlice_coord, ite_eq_right (ne_of_lt hj), map_zero, zero_add]
  exact sum_mem fun l _ ↦ Submodule.smul_of_tower_mem _ _ (coord_mem_regularIdeal l hj)

variable {ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f) [Fintype ν]
  (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The normal form of a connection on the disc is defined on the disc**: its Drinfeld–Sokolov
coordinates are power series. -/
theorem normalFormCoordinates_mem_range_ofPowerSeries {a : currentAlgebra K 𝔤}
    (ha : a ∈ orderSubmodule K 𝔤 0) (j : ν) :
    t.normalFormCoordinates (relativeLaurentSeriesDerivation K K) p a j ∈
      Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  by_cases haf : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange K⸨X⸩
  swap
  · exact ⟨0, by rw [t.normalFormCoordinates_of_notMem _ p haf, map_zero, Pi.zero_apply]⟩
  have hf : (1 : K⸨X⸩) ⊗ₜ[K] f ∈ orderSubmodule K 𝔤 0 :=
    single_tmul_mem_orderSubmodule K 𝔤 le_rfl 1 f
  -- The connection comes from one over the power series, and the normal form is natural.
  obtain ⟨v, hv, hva⟩ := exists_mem_baseChange_rTensor_ofPowerSeriesAlg_eq (sub_mem ha hf) haf
  have hmap : ExtendScalars.map (HahnSeries.ofPowerSeriesAlg ℤ K) LieHom.id (1 ⊗ₜ f + v) = a := by
    have hid : ((LieHom.id : 𝔤 →ₗ⁅K⁆ 𝔤) : 𝔤 →ₗ[K] 𝔤) = LinearMap.id := by ext; simp
    rw [map_add, ExtendScalars.map_apply_tmul, map_one, LieHom.id_apply, ← eq_sub_iff_add_eq',
      ← hva, ExtendScalars.map_apply, hid, LinearMap.rTensor_def]
  rw [← hmap, t.normalFormCoordinates_map p (δ := PowerSeries.derivative.restrictScalars K) _
    (relativeLaurentSeriesDerivation_ofPowerSeriesAlg K K) (by rwa [add_sub_cancel_left])]
  exact ⟨_, (congrFun (HahnSeries.coe_ofPowerSeriesAlg ..) _).symm⟩

end Slice

/-! ### Regular opers -/

section DrinfeldSokolov

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
  (hκb : Function.Bijective κ) {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype ν] (p : Basis ν K (ad K 𝔤 e).ker)

include t hκb in
/-- **Invariant functions vanishing on regular opers.** The restriction to the slice of a function
in the normalizer of the ideal of the level set vanishes on regular opers exactly when the function
is the sum of a function in the ideal of the level set and a function vanishing on regular
connections. -/
theorem restrictSlice_mem_regularIdeal_iff {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g ∈ regularIdeal ν K ↔
      g ∈ levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f) ⊔ regularIdeal ι K := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (mem_levelIdeal_sup_regularIdeal_iff c hκb).2 fun A hA hA' ↦ ?_
    -- The value at `A` is the value of the restriction at the coordinates of `A`.
    rw [← evalReduced_mk c hκ hκs hA ⟨g, hg⟩, ← eval_drinfeldSokolovEquiv c hκ hκs hκb t p hA,
      drinfeldSokolovEquiv_mk]
    exact (forall_mem_regularIdeal_eval_eq_zero_iff K _).2
      (normalFormCoordinates_mem_range_ofPowerSeries t p hA') _ h
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 h
    have hu' := (isCoisotropic_levelIdeal_positiveNilradical b c hκ hκs
      t.f_mem_ofEigenspaceAd_layer_neg_two).mem_normalizer hu
    rw [map_add, (restrictSlice_eq_zero_iff c hκ hκs hκb t p hu').2 hu, zero_add]
    exact restrictSlice_mem_regularIdeal c κ f _ hv

/-- **Regular opers are coisotropic**: for the Drinfeld–Sokolov bracket, the bracket of two
functions vanishing on regular opers vanishes on regular opers. -/
theorem isCoisotropic_regularIdeal_drinfeldSokolovOperPoisson :
    (drinfeldSokolovOperPoisson c hκ hκs hκb t p).IsCoisotropic (regularIdeal ν K) := by
  have key {u : LaurentCoordinateAlgebra ν K} (hu : u ∈ regularIdeal ν K) :
      extendSlice c hκb t p u ∈
        levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f) ⊔ regularIdeal ι K :=
    (restrictSlice_mem_regularIdeal_iff c hκ hκs hκb t p
      (extendSlice_mem_normalizer c hκ hκs hκb t p u)).1 (by rwa [restrictSlice_extendSlice])
  refine (PoissonBracket.isCoisotropic_iff _).2 fun u₁ hu₁ u₂ hu₂ ↦ ?_
  have h₁ := extendSlice_mem_normalizer c hκ hκs hκb t p u₁
  have h₂ := extendSlice_mem_normalizer c hκ hκs hκb t p u₂
  rw [drinfeldSokolovOperPoisson_apply, restrictSlice_mem_regularIdeal_iff c hκ hκs hκb t p
    ((affinePoisson c hκ hκs).apply_mem_normalizer h₁ h₂)]
  exact (isCoisotropic_levelIdeal_positiveNilradical b c hκ hκs
    t.f_mem_ofEigenspaceAd_layer_neg_two).apply_mem_sup
    (isCoisotropic_regularIdeal_affinePoisson c hκ hκs) h₁ h₂ (key hu₁) (key hu₂)

/-- The **conormal Lie–Rinehart algebra of regular opers**: the module `I ⧸ I ^ 2` of the ideal `I`
of regular opers, over the algebra of functions on regular opers, with the bracket and the action
induced by the Drinfeld–Sokolov bracket. -/
abbrev DrinfeldSokolovConormal : Type _ :=
  (drinfeldSokolovOperPoisson c hκ hκs hκb t p).Conormal
    ((PoissonBracket.isCoisotropic_iff _).1
      (isCoisotropic_regularIdeal_drinfeldSokolovOperPoisson c hκ hκs hκb t p))

variable {g₁ g₂ : LaurentCoordinateAlgebra ι K}
  (hg₁ : g₁ ∈ (affinePoisson c hκ hκs).normalizer
    (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
  (hg₂ : g₂ ∈ (affinePoisson c hκ hκs).normalizer
    (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
  (h₁ : restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g₁ ∈ regularIdeal ν K)

include hg₁ hg₂

/-- **The bracket of conormal vectors** defined by invariant functions `g₁` and `g₂` on connections
is defined by their affine Poisson bracket. -/
theorem toConormal_restrictSlice_lie_toConormal_restrictSlice
    (h₂ : restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g₂ ∈ regularIdeal ν K) :
    (⁅(drinfeldSokolovOperPoisson c hκ hκs hκb t p).toConormal _ ⟨_, h₁⟩,
        (drinfeldSokolovOperPoisson c hκ hκs hκb t p).toConormal _ ⟨_, h₂⟩⁆ :
          DrinfeldSokolovConormal c hκ hκs hκb t p) =
      (drinfeldSokolovOperPoisson c hκ hκs hκb t p).toConormal _
        ⟨restrictSlice c κ f (fun j ↦ (p j : 𝔤)) (affinePoisson c hκ hκs g₁ g₂),
          drinfeldSokolovOperPoisson_restrictSlice c hκ hκs hκb t p hg₁ hg₂ ▸
            (PoissonBracket.isCoisotropic_iff _).1
              (isCoisotropic_regularIdeal_drinfeldSokolovOperPoisson c hκ hκs hκb t p) _ h₁ _ h₂⟩ :=
  (PoissonBracket.toConormal_lie_toConormal ..).trans <| congrArg _ <| Subtype.ext <|
    drinfeldSokolovOperPoisson_restrictSlice c hκ hκs hκb t p hg₁ hg₂

/-- **The action of a conormal vector** defined by an invariant function `g₁` on connections, on the
restriction to regular opers of an invariant function `g₂`, is given by their affine Poisson
bracket. -/
theorem toConormal_restrictSlice_lie_mk_restrictSlice :
    ⁅((drinfeldSokolovOperPoisson c hκ hκs hκb t p).toConormal _ ⟨_, h₁⟩ :
        DrinfeldSokolovConormal c hκ hκs hκb t p),
      Ideal.Quotient.mk (regularIdeal ν K) (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g₂)⁆ =
      Ideal.Quotient.mk _
        (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) (affinePoisson c hκ hκs g₁ g₂)) := by
  rw [PoissonBracket.toConormal_lie_mk,
    drinfeldSokolovOperPoisson_restrictSlice c hκ hκs hκb t p hg₁ hg₂]

end DrinfeldSokolov

end TauCeti.CurrentAlgebra
