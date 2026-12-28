/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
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
affine Poisson bracket (`TauCeti.CurrentAlgebra.isCoisotropic_regularIdeal_affinePoisson`). Let `J`
be the ideal of the level set `d + (f + 𝔟((t))) dt` of the Drinfeld–Sokolov reduction, and `R` the
ideal of regular connections. A function lies in `J ⊔ R` exactly when it vanishes at the regular
connections in the level set (`TauCeti.CurrentAlgebra.mem_levelIdeal_sup_regularIdeal_iff`). The
normal form of such a connection is regular, because it can be computed over the power series. So a
function in the normalizer of `J` restricts to a function vanishing on regular opers exactly when it
lies in `J ⊔ R`. Since `J` and `R` are coisotropic, the functions in the normalizer which lie in
`J ⊔ R` are closed under the bracket (`TauCeti.PoissonBracket.IsCoisotropic.apply_mem_sup`).

The ideal of regular opers is not a Poisson ideal in general; for `PGL₂` and its explicit bracket
see `TauCeti.ProjectiveGeneralLinear.exists_completedOperPoisson_notMem_regularIdeal`.

## Main definitions

* `TauCeti.CurrentAlgebra.DrinfeldSokolovConormal`: the conormal Lie–Rinehart algebra of regular
  opers.

## Main results

* `IsSl2Triple.normalFormCoordinates_mem_range_ofPowerSeries`: the normal form of a connection on
  the disc is defined on the disc.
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

/-! ### Regular connections and the slice -/

section Slice

/-- Functions in the ideal of regular coordinate tuples restrict to functions vanishing on the
regular tuples `q` of the slice `d + (f + ∑ j, q j ⊗ p j) dt`. No condition on `κ` is needed. If `κ`
identifies `𝔤` with its dual, the regular coordinate tuples are the coordinates of the regular
connections. -/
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

/-- **The normal form of a connection on the disc is defined on the disc.** If `d + a dt` is a
connection on the disc and `a - f` has nonnegative weight, then the Drinfeld–Sokolov coordinates of
`d + a dt` are power series. If `a - f` does not have nonnegative weight, the statement holds
because the coordinates are zero by convention. -/
theorem _root_.IsSl2Triple.normalFormCoordinates_mem_range_ofPowerSeries {a : currentAlgebra K 𝔤}
    (ha : a ∈ orderSubmodule K 𝔤 0) (j : ν) :
    t.normalFormCoordinates (relativeLaurentSeriesDerivation K K) p a j ∈
      Set.range (HahnSeries.ofPowerSeries ℤ K) := by
  by_cases haf : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange K⸨X⸩
  swap
  · exact ⟨0, by rw [t.normalFormCoordinates_of_notMem _ p haf, map_zero, Pi.zero_apply]⟩
  have hf : (1 : K⸨X⸩) ⊗ₜ[K] f ∈ orderSubmodule K 𝔤 0 :=
    tmul_mem_orderSubmodule K 𝔤 0 (by simp) f
  -- The connection comes from one over the power series, and the normal form is natural.
  obtain ⟨v, hv, hva⟩ := exists_mem_baseChange_rTensor_ofPowerSeriesAlg_eq (sub_mem ha hf) haf
  have hid : ((LieHom.id : 𝔤 →ₗ⁅K⁆ 𝔤) : 𝔤 →ₗ[K] 𝔤) = LinearMap.id := by ext; simp
  have hv' : ExtendScalars.map (HahnSeries.ofPowerSeriesAlg ℤ K) LieHom.id v = a - 1 ⊗ₜ f := by
    simpa only [ExtendScalars.map_apply, hid, LinearMap.rTensor_def] using hva
  have hmap : ExtendScalars.map (HahnSeries.ofPowerSeriesAlg ℤ K) LieHom.id (1 ⊗ₜ f + v) = a := by
    simp [hv']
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
      (t.normalFormCoordinates_mem_range_ofPowerSeries p hA') _ h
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
