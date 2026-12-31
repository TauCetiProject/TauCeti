/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Point
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Model
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
import TauCeti.Geometry.Manifold.CoordinateBall

/-!
# Dividing an orientation of a product by an orientation of a factor

Let `N` and `V` be manifolds of dimensions `p` and `q`. Orientations of `N` and of `V` have a
product, an orientation of `N × V` (`TauCeti.HomologicalOrientation.prod`), whose local orientation
at `(x, y)` is the local cross product of those at `x` and `y`
(`TauCeti.HomologicalOrientation.coe_prod_apply_eq_localHomologyPointCross`). This file goes back:
if `V` is connected and oriented, every orientation of `N × V` is the product of exactly one
orientation of `N` with that of `V`
(`TauCeti.HomologicalOrientation.existsUnique_eq_localHomologyPointCross`). At each point `x` of `N`
there is a sign by which the given orientation differs from a product near `x`, and it does not vary
along `{x} × V`. The quotient orientation exists without any orientation of `N` given beforehand, so
`N` is then orientable.

If instead `N` is connected and oriented, the local orientations of `N × V` along `N × {y}` are the
products of those of `N` with one class of `V` at `y`
(`TauCeti.HomologicalOrientation.exists_forall_eq_localHomologyPointCross_right`).

Division orients the factors of the faces of an oriented manifold with corners: where a face is a
product `N × V` with `V` oriented and connected, the boundary orientation of the face orients `N`.

## Main results

In the namespace `TauCeti.HomologicalOrientation`:

* `existsUnique_eq_localHomologyPointCross`: division by an orientation of a connected second
  factor.
* `exists_forall_eq_localHomologyPointCross_right`: along a connected oriented first factor, the
  other factor is constant.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (orientations as
  locally consistent choices of generators) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory Module Metric Set Topology

namespace TauCeti

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}

variable {N V F G : Type} [TopologicalSpace N] [T2Space N] [TopologicalSpace V] [T2Space V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace E N] [ChartedSpace F V]
  [ChartedSpace G (N × V)] {p q : ℕ}

/-- The local orientation of the product orientation at `(x, y)` is the product of the local
orientations at the points `x` and `y`. -/
theorem coe_prod_apply_eq_localHomologyPointCross (hp : finrank ℝ E = p)
    [ChartedSpace (E × F) (N × V)] (o₁ : HomologicalOrientation N E p)
    (o₂ : HomologicalOrientation V F q) (x : N) (y : V) :
    (prod hp o₁ o₂ (x, y)).val = localHomologyPointCross rfl (o₁ x).val (o₂ y).val := by
  rw [coe_prod_apply, localHomologyPointCross_rfl, localHomologyCrossLeft_apply]

/-- Near a point of `N`, the local orientations of an orientation of `N × V` are products of the
restrictions of one class of `N` with the local orientations of `V`. -/
private lemma exists_mem_nhds_eq_localHomologyPointCross [ConnectedSpace V] (hp : finrank ℝ E = p)
    (hq : finrank ℝ F = q) (hd : p + q = d)
    (o : HomologicalOrientation (N × V) G d) (oV : HomologicalOrientation V F q) (x₀ : N) :
    ∃ K ∈ 𝓝 x₀, ∃ β : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) K p,
      ∀ x (hx : x ∈ K), ∃ z : LocalOrientation N x p,
        localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) p β =
          z.val ∧ ∀ y, (o (x, y)).val = localHomologyPointCross hd z.val (oV y).val := by
  subst hd
  -- A coordinate ball `j : E → N` around `x₀`.
  obtain ⟨κ, hκ, hκx⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq (E := E) (mem_univ x₀)
  let j : E → N := Subtype.val ∘ κ
  have hj : IsOpenEmbedding j := isOpen_univ.isOpenEmbedding_subtypeVal.comp hκ
  have hjV : IsOpenEmbedding (Prod.map j (id : V → V)) := hj.prodMap .id
  let : ChartedSpace (E × F) (E × V) := prodChartedSpace E E F V
  let : ChartedSpace (E × F) (N × V) := prodChartedSpace E N F V
  -- On the connected manifold `E × V` the orientation is a product, up to a sign.
  obtain ⟨oE, hoE⟩ : ∃ oE : HomologicalOrientation E E p,
      (o.changeModel (E × F)).comap hjV = prod hp oE oV := by
    obtain ⟨oE⟩ := nonempty_of_simplyConnectedSpace (M := E) (E := E) hp
    rcases eq_or_eq_neg (by rw [finrank_prod, hp, hq]) (prod hp oE oV)
      ((o.changeModel (E × F)).comap hjV) with h | h
    · exact ⟨oE, h⟩
    · exact ⟨-oE, h.trans (neg_prod hp oE oV).symm⟩
  have hK := isCompact_closedBall (0 : E) 1
  have hjK : j ⁻¹' (j '' closedBall 0 1) ⊆ closedBall 0 1 :=
    (hj.injective.preimage_image _).subset
  refine ⟨j '' closedBall 0 1, ?_, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
    ⟨j, hj.continuous⟩ hjK p (oE.fundamentalClassOn hp hK), ?_⟩
  · simpa only [j, Function.comp_apply, hκx] using
      hj.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : E) one_pos)
  rintro _ ⟨e, he, rfl⟩
  have hje : j ⁻¹' {j e} ⊆ {e} := fun v hv ↦ hj.injective hv
  refine ⟨hj.localOrientationEquiv e p (oE e), ?_, fun y ↦ ?_⟩
  · rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
      ← oE.localHomologyRestriction_fundamentalClassOn hp hK he, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
  · have hjVe : Prod.map j (id : V → V) ⁻¹' {Prod.map j id (e, y)} ⊆ {(e, y)} :=
      fun v hv ↦ hjV.injective hv
    have h := localHomologyMap_comap_apply (o.changeModel (E × F)) hjV (e, y) hjVe
    rw [hoE, coe_prod_apply_eq_localHomologyPointCross, changeModel_apply] at h
    rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
    -- By definition, the map `⟨Prod.map j id, _⟩` of `h` is `ContinuousMap.prodMap ⟨j, _⟩ (.id V)`,
    -- and its value `Prod.map j id (e, y)` is `(j e, y)`.
    exact h.symm.trans (localHomologyMap_prodMap_id_localHomologyPointCross ⟨j, hj.continuous⟩
      hje hjVe rfl _ _)

/-- **Dividing an orientation by an orientation of a factor.** Let `N` and `V` be manifolds, `V`
connected. An orientation `o` of `N × V` is the product of exactly one orientation of `N` with a
given orientation `oV` of `V`. -/
theorem existsUnique_eq_localHomologyPointCross [ConnectedSpace V] (hp : finrank ℝ E = p)
    (hq : finrank ℝ F = q) (hd : p + q = d)
    (o : HomologicalOrientation (N × V) G d) (oV : HomologicalOrientation V F q) :
    ∃! oN : HomologicalOrientation N E p, ∀ x y,
      (o (x, y)).val = localHomologyPointCross hd (oN x).val (oV y).val := by
  choose K hK β hβ using exists_mem_nhds_eq_localHomologyPointCross (E := E) hp hq hd o oV
  choose z hz hzo using fun x₀ x (hx : x ∈ K x₀) ↦ hβ x₀ x hx
  have hmem (x : N) := mem_of_mem_nhds (hK x)
  obtain ⟨y₀⟩ := ConnectedSpace.toNonempty (X := V)
  -- The factor at `x` is determined by the orientation of `N × V` at `(x, y₀)`.
  have hinj (x : N) := (oV y₀).property.localHomologyPointCross_left_injective (E := E) (x := x)
    hp hq hd
  refine ⟨.ofLocalClass (fun x ↦ z x x (hmem x)) fun x₀ ↦ ⟨K x₀, hK x₀, β x₀, fun x hx ↦ ?_⟩,
    fun x y ↦ by rw [ofLocalClass_apply, ← hzo], fun o' ho' ↦ ext fun x ↦ Subtype.ext ?_⟩
  · exact (hz x₀ x hx).trans (hinj x ((hzo x₀ x hx y₀).symm.trans (hzo x x (hmem x) y₀)))
  · rw [ofLocalClass_apply]
    exact hinj x ((ho' x y₀).symm.trans (hzo x x (hmem x) y₀))

/-- **The factor along a connected oriented first factor is constant.** Let `N` and `V` be
manifolds, `N` connected with an orientation `oN`, and let `y ∈ V`. The local orientations of an
orientation `o` of `N × V` at the points `(x, y)` are the products of the local orientations of
`oN` with one local class of `V` at `y`. -/
theorem exists_forall_eq_localHomologyPointCross_right [ConnectedSpace N] (hp : finrank ℝ E = p)
    (hq : finrank ℝ F = q) (hd : p + q = d)
    (o : HomologicalOrientation (N × V) G d) (oN : HomologicalOrientation N E p) (y : V) :
    ∃ c : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set V) q,
      ∀ x, (o (x, y)).val = localHomologyPointCross hd (oN x).val c := by
  let : ChartedSpace (F × E) (V × N) := prodChartedSpace F V E N
  let : ChartedSpace (E × F) (N × V) := prodChartedSpace E N F V
  let : ChartedSpace (E × F) (V × N) := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := F × E) (V × N)
    (by rw [finrank_prod, finrank_prod, Nat.add_comm])
  have hs := (Homeomorph.prodComm V N).isOpenEmbedding
  obtain ⟨oV, hoV, -⟩ := existsUnique_eq_localHomologyPointCross (E := F) hq hp
    ((Nat.add_comm q p).trans hd) ((o.changeModel (E × F)).comap hs) oN
  refine ⟨((-1 : ℤ) ^ (q * p)) • (oV y).val, fun x ↦ ?_⟩
  rw [localHomologyPointCross_zsmul_right,
    ← localHomologyMap_prodSwap_localHomologyPointCross hq hp ((Nat.add_comm q p).trans hd) hd,
    ← hoV, ← changeModel_apply o (E × F)]
  -- By definition, the map `⟨Homeomorph.prodComm V N, _⟩` is `ContinuousMap.prodSwap`, and its
  -- value `Homeomorph.prodComm V N (y, x)` is `(x, y)`.
  exact ((o.changeModel (E × F)).localHomologyMap_comap_apply hs (y, x)
    (ContinuousMap.preimage_prodSwap_singleton y x).subset).symm

end HomologicalOrientation

end TauCeti
