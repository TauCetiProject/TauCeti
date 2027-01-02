/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.HomotopyCartesian
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.SerreFibration
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization
import TauCeti.Topology.Homotopy.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.Simplex
import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
import TauCeti.Topology.Homotopy.MappingPath.Exact
import TauCeti.Topology.Homotopy.MappingPath.Lift
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# The realization of the singular simplicial set of a space

For a topological space `T`, the counit `|Sing T| ⟶ T` of the adjunction between geometric
realization and singular simplicial sets evaluates singular simplices: it sends the point of a
singular simplex `σ : Δⁿ → T` with barycentric coordinates `w` to `σ w`
(`TopCat.sSetTopAdj_counit_app_toTopObjMk`). This file proves the theorem of Giever and Milnor that
it is a weak homotopy equivalence (`TopCat.isWeakHomotopyEquivalence_sSetTopAdj_counit_app`). So
every space is, naturally, weakly equivalent to the realization of a simplicial set.

The counit is surjective on homotopy groups, since a map `Δⁿ → T` sending the boundary of `Δⁿ` to a
point `t` is itself a singular simplex, and its characteristic map `Δⁿ → |Sing T|` lifts it and
sends the boundary to the vertex `t`. Injectivity is proved by induction on the degree, for all
spaces at once. Let `P → T` be the fibration of paths ending at `t`, with fibre `F` over `t`. Its
singular map is a Kan fibration, so `|Sing F|` is the homotopy fibre of `|Sing P| → |Sing T|`, and
`|Sing P|` is contractible like `P`. The boundary maps
`π_{n+1}(|Sing T|) → π_n(|Sing F|)` and `π_{n+1}(T) → π_n(F)` are compatible with the counits, and
the first one has trivial kernel. So if the counit of `F` is injective on `π_n`, the counit of `T`
has trivial kernel on `π_{n+1}`.

## Main results

* `TopCat.sSetTopAdj_counit_app_toTopObjMk`: the counit evaluates singular simplices.
* `TopCat.isWeaklyContractible_toSSet_obj`: the singular simplicial set of a contractible space is
  weakly contractible.
* `TopCat.isWeakHomotopyEquivalence_sSetTopAdj_counit_app`: the counit `|Sing T| ⟶ T` is a weak
  homotopy equivalence.

## References

* J. Milnor, *The geometric realization of a semi-simplicial complex*, Ann. of Math. **65** (1957),
  357–362, Theorem 4.
* J. B. Giever, *On the equivalence of two singular homology theories*, Ann. of Math. **51** (1950),
  178–191.
* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Chapter I, Proposition 11.1.
-/

public section

open CategoryTheory Simplicial SSet Convexity TauCeti TauCeti.TopCat
open scoped Topology.Homotopy

universe u

namespace TopCat

/-- The counit `|Sing T| ⟶ T` evaluates singular simplices: it sends the point of `σ` with
barycentric coordinates `w` to `σ w`. -/
theorem sSetTopAdj_counit_app_toTopObjMk (T : TopCat.{u}) {n : ℕ} (σ : (toSSet.obj T) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    sSetTopAdj.counit.app T (toTopObjMk σ w) = T.toSSetObjEquiv _ σ w := by
  rw [apply_toTopObjMk, Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
  rfl

/-- The counit `|Sing T| ⟶ T` as a continuous map. -/
private noncomputable abbrev counitMap (T : TopCat.{u}) : C(|toSSet.obj T|, T) :=
  (sSetTopAdj.counit.app T).hom

/-- The vertex of `|Sing T|` given by a point of `T`. -/
private noncomputable abbrev vertex {T : TopCat.{u}} (t : T) : |toSSet.obj T| :=
  toTopPoint (toSSetObj₀Equiv.symm t)

private theorem counitMap_vertex {T : TopCat.{u}} (t : T) : counitMap T (vertex t) = t := by
  refine (congrArg _ (toTopPoint_eq_toTopObjMk _ default)).trans
    ((sSetTopAdj_counit_app_toTopObjMk T _ _).trans ?_)
  rw [← TopCat.toSSetObj₀Equiv_apply, Equiv.apply_symm_apply]

private theorem counitMap_naturality {S T : TopCat.{u}} (f : S ⟶ T) :
    (counitMap T).comp (toTop.map (toSSet.map f)).hom = f.hom.comp (counitMap S) :=
  congrArg Hom.hom (sSetTopAdj.counit.naturality f)

private theorem toTop_map_vertex {S T : TopCat.{u}} (f : S ⟶ T) (s : S) :
    toTop.map (toSSet.map f) (vertex s) = vertex (f s) := by
  rw [toTop_map_toTopPoint, toSSet_map_app_toSSetObj₀Equiv_symm]

/-- The singular simplicial set of a contractible space is weakly contractible. -/
instance isWeaklyContractible_toSSet_obj (T : TopCat.{u}) [ContractibleSpace T] :
    IsWeaklyContractible (toSSet.obj T) :=
  .of_homotopy (x := toSSetObj₀Equiv.symm (Classical.arbitrary T))
    (Homotopy.ofTop (ContinuousMap.homotopic_of_contractibleSpace _ _).some)

/-- The counit `|Sing T| ⟶ T` is surjective on homotopy groups at the vertex of a point `t`. -/
private theorem surjective_map_counit (T : TopCat.{u}) (t : T) (n : ℕ) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin (n + 1)) (counitMap T) (counitMap_vertex t)) := by
  intro b
  induction b using Quotient.inductionOn with | h γ => ?_
  -- The loop `γ` is a map `φ` from a simplex to `T`, which is constant on the boundary.
  obtain ⟨φ, rfl⟩ := (GenLoop.simplexEquiv T t (n + 1)).surjective γ
  let σ : (toSSet.obj T) _⦋n + 1⦌ := (T.toSSetObjEquiv _).symm φ.val
  have hδ (i : Fin (n + 2)) : (toSSet.obj T).δ i σ =
      (toSSet.obj T).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (toSSetObj₀Equiv.symm t) := by
    refine δ_toSSetObjEquiv_symm_eq _ i (.const _ t) fun z ↦ φ.property i z
  let ψ : C(StdSimplex ℝ (Fin (n + 2)), |toSSet.obj T|) := ⟨toTopObjMk σ, continuous_toTopObjMk σ⟩
  have hψ (i : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))) :
      ψ (z.map i.succAbove) = toTopPoint (toSSetObj₀Equiv.symm t) := by
    refine (toTopObjMk_δ i σ z).symm.trans ?_
    rw [hδ, toTopObjMk_map, ← toTopPoint_eq_toTopObjMk]
  refine ⟨⟦GenLoop.simplexEquiv _ _ (n + 1) ⟨ψ, hψ⟩⟧, ?_⟩
  rw [HomotopyGroup.map_mk]
  refine congrArg _ (GenLoop.ext _ _ fun z ↦ ?_)
  rw [GenLoop.simplexEquiv_apply, GenLoop.map_apply, GenLoop.simplexEquiv_apply]
  exact (sSetTopAdj_counit_app_toTopObjMk T σ _).trans (by rw [Equiv.apply_symm_apply])

/-- In a map between two homotopy-cartesian squares whose lower left corners `O'` and `O` are
contractible, the map of homotopy fibres of the right vertical maps is injective on homotopy groups
if the map of upper left corners is: the homotopy fibres are weakly equivalent to these corners. -/
private theorem injective_map_mappingPathFiber {F E O B F' E' O' B' : Type*} [TopologicalSpace F]
    [TopologicalSpace E] [TopologicalSpace O] [TopologicalSpace B] [TopologicalSpace F']
    [TopologicalSpace E'] [TopologicalSpace O'] [TopologicalSpace B'] [ContractibleSpace O]
    [ContractibleSpace O'] {α : C(F, E)} {q : C(F, O)} {p : C(E, B)} {h : C(O, B)}
    {α' : C(F', E')} {q' : C(F', O')} {p' : C(E', B')} {h' : C(O', B')}
    {hc : p.comp α = h.comp q} {hc' : p'.comp α' = h'.comp q'} (H : IsHomotopyCartesian hc)
    (H' : IsHomotopyCartesian hc') {cF : C(F', F)} {cE : C(E', E)} {cO : C(O', O)} {cB : C(B', B)}
    (hα : cE.comp α' = α.comp cF) (hq : cO.comp q' = q.comp cF) (hp : cB.comp p' = p.comp cE)
    (hh : cB.comp h' = h.comp cO) (o : O')
    {b' : B'} (ho : h' o = b') {b : B} (hb : cB b' = b) (N : Type*) [Finite N]
    (hF : ∀ x, Function.Injective (HomotopyGroup.map (N := N) cF (rfl : cF x = cF x)))
    {y : MappingPathFiber p' b'} {z : MappingPathFiber p b}
    (hy : MappingPathFiber.map cE cB hp hb y = z) :
    Function.Injective (HomotopyGroup.map (N := N) (MappingPathFiber.map cE cB hp hb) hy) := by
  subst ho hy
  obtain rfl : h (cO o) = b := (DFunLike.congr_fun hh o).symm.trans hb
  refine (((isHomotopyCartesian_iff_forall_mappingPathFiber hc').1 H' o
    ).forall_injective_map_iff_of_comp_eq
      ((isHomotopyCartesian_iff_forall_mappingPathFiber hc).1 H (cO o))
      (i := MappingPathFiber.map cF cO hq rfl) (ContinuousMap.ext fun x ↦ Subtype.ext ?_) N).2 ?_ y
  · simp only [ContinuousMap.comp_apply, MappingPathFiber.map_val]
    refine Prod.ext (DFunLike.congr_fun hα _).symm (ContinuousMap.ext fun t ↦ ?_)
    exact (DFunLike.congr_fun hh _).symm
  · refine ((MappingPathFiber.projHomotopyEquiv q' o).isWeakHomotopyEquivalence
      ).forall_injective_map_iff_of_comp_eq
        (MappingPathFiber.projHomotopyEquiv q (cO o)).isWeakHomotopyEquivalence ?_ N |>.1 hF
    rw [MappingPathFiber.projHomotopyEquiv_toFun, MappingPathFiber.projHomotopyEquiv_toFun,
      MappingPathFiber.proj_comp_map]

/-- If the counits of all spaces are injective on `π_k`, then the counit of `T` is injective on
`π_{k+1}` at the vertex of a point `t`. -/
private theorem injective_map_counit_succ {k : ℕ}
    (ih : ∀ (T : TopCat.{u}) (x : |toSSet.obj T|), Function.Injective
      (HomotopyGroup.map (N := Fin k) (counitMap T) (rfl : counitMap T x = counitMap T x)))
    (T : TopCat.{u}) (t : T) :
    Function.Injective
      (HomotopyGroup.map (N := Option (Fin k)) (counitMap T) (counitMap_vertex t)) := by
  -- The fibration `p : P ⟶ T` of paths ending at `t`, and its base change to the point `t`.
  let P := TopCat.of (MappingPathFiber (.id T) t)
  let p : P ⟶ T := TopCat.ofHom (MappingPathFiber.proj (.id T) t)
  have hp : serreFibrations p :=
    (MappingPathFiber.isHurewiczFibration_proj.{0} (.id T) t).mem_serreFibrations
  let g : TopCat.of PUnit.{u + 1} ⟶ T := TopCat.ofHom (.const _ t)
  have sq := TopCat.isPullback_pullbackSnd_pullbackFst g p
  have : (toSSet.{u}).IsRightAdjoint := sSetTopAdj.isRightAdjoint
  have := fibration_toSSet_map_of_mem_serreFibrations hp
  -- The base point `e` of `P`, and the corresponding vertex `e'` of `|Sing P|`.
  let e : p ⁻¹' {t} := ⟨⟨(t, .const _ t), rfl, rfl⟩, MappingPathFiber.proj_apply _ _ _⟩
  have he : p e.val = t := e.property
  let e' : toTop.map (toSSet.map p) ⁻¹' {vertex t} :=
    ⟨vertex e.val, (toTop_map_vertex p _).trans (congrArg vertex he)⟩
  have sqc : CommSq (sSetTopAdj.counit.app P) (toTop.map (toSSet.map p)) p
      (sSetTopAdj.counit.app T) := ⟨(sSetTopAdj.counit.naturality p).symm⟩
  -- It suffices that the counit has trivial kernel. The boundary maps intertwine it with the map
  -- of homotopy fibres, which is injective.
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (counitMap T) (counitMap_vertex t))).2
    fun a ha ↦ ?_
  have hsq := TopCat.Hom.homotopyFiberBoundary_map (N := Fin k) _ e' sqc (counitMap_vertex t)
    (e' := e) (counitMap_vertex e.val) a
  have hV := injective_map_mappingPathFiber
    ((CommSq.isHomotopyCartesian_iff _).1 (sq.isHomotopyCartesian_of_right hp))
    ((CommSq.isHomotopyCartesian_iff _).1
      (isHomotopyCartesian_toTop_map_of_fibration (sq.map toSSet)))
    (counitMap_naturality _) (counitMap_naturality _) (counitMap_naturality p)
    (counitMap_naturality g) (vertex PUnit.unit) (toTop_map_vertex g _) (counitMap_vertex t) (Fin k)
    (ih _) ((MappingPathFiber.map_ofFiber _ _ _ (counitMap_vertex t) e').trans
      (congrArg _ (Subtype.ext (counitMap_vertex e.val) : _ = e)))
  have ha' : HomotopyGroup.map (counitMap T) (counitMap_vertex t) a = ⟦GenLoop.const⟧ := ha
  have h₀ := hV (((hsq.symm.trans (congrArg _ ha')).trans
    (TopCat.Hom.homotopyFiberBoundary_const p e _)).trans
      ((HomotopyGroup.map_mk _ _ _).trans (congrArg _ (GenLoop.map_const _ _))).symm)
  -- So the boundary of `a` is trivial, and `a` comes from the contractible space `|Sing P|`.
  obtain ⟨d, rfl⟩ :=
    (TopCat.Hom.mem_range_homotopyGroupMap_iff_homotopyFiberBoundary_eq _ e').2 h₀
  have : ContractibleSpace |toSSet.obj P| := inferInstance
  rw [Subsingleton.elim d 1]
  exact map_one (HomotopyGroup.mapHom _ _)

/-- Every point of `|Sing T|` is joined to the vertex of a point of `T`. -/
private theorem exists_joined_vertex {T : TopCat.{u}} (x : |toSSet.obj T|) :
    ∃ t : T, Joined (vertex t) x := by
  obtain ⟨v, hv⟩ := exists_joined_toTopPoint x
  exact ⟨toSSetObj₀Equiv v, by rwa [vertex, Equiv.symm_apply_apply]⟩

/-- Two points of `|Sing T|` are joined when their images in `T` are. -/
private theorem joined_of_joined_counitMap {T : TopCat.{u}} {x y : |toSSet.obj T|}
    (h : Joined (counitMap T x) (counitMap T y)) : Joined x y := by
  obtain ⟨s, hs⟩ := exists_joined_vertex x
  obtain ⟨t, ht⟩ := exists_joined_vertex y
  have hst : Joined s t := by
    have := (hs.map (counitMap T).continuous).trans
      (h.trans (ht.map (counitMap T).continuous).symm)
    rwa [counitMap_vertex, counitMap_vertex] at this
  have hv : ZerothHomotopy.mk (vertex s) = ZerothHomotopy.mk (vertex t) := by
    rw [← π₀EquivZerothHomotopy_mk, ← π₀EquivZerothHomotopy_mk, ← TopCat.zerothHomotopyEquiv_mk,
      ← TopCat.zerothHomotopyEquiv_mk, ZerothHomotopy.sound hst.somePath]
  have hv' : Joined (vertex s) (vertex t) := Quotient.exact hv
  exact (hs.symm.trans hv').trans ht

/-- The counit is injective on homotopy groups. -/
private theorem injective_map_counit (k : ℕ) (T : TopCat.{u}) (x : |toSSet.obj T|) :
    Function.Injective
      (HomotopyGroup.map (N := Fin k) (counitMap T) (rfl : counitMap T x = counitMap T x)) := by
  induction k generalizing T with
  | zero =>
    exact HomotopyGroup.map_injective_of_isEmpty_of_joined _ rfl fun _ _ ↦
      joined_of_joined_counitMap
  | succ k ih =>
    obtain ⟨t, ⟨γ⟩⟩ := exists_joined_vertex x
    refine ((counitMap T).injective_map_iff_of_path γ).1 ?_
    rw [HomotopyGroup.map_eq_congrEquiv_symm_comp _ _ (finSuccEquiv k), Equiv.comp_injective,
      Equiv.injective_comp]
    exact (HomotopyGroup.injective_map_congr rfl _ _).1 (injective_map_counit_succ ih T t)

/-- **The realization of the singular simplicial set.** For every topological space `T`, the counit
`|Sing T| ⟶ T` of the adjunction between geometric realization and singular simplicial sets is a
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_sSetTopAdj_counit_app (T : TopCat.{u}) :
    (sSetTopAdj.counit.app T).hom.IsWeakHomotopyEquivalence := by
  refine ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2
    ⟨fun t ↦ ⟨vertex t, (counitMap_vertex t).symm ▸ .refl _⟩, fun _ _ ↦ joined_of_joined_counitMap,
      fun n x ↦ ⟨injective_map_counit _ T x, ?_⟩⟩
  obtain ⟨t, ⟨γ⟩⟩ := exists_joined_vertex x
  refine ((counitMap T).surjective_map_iff_of_path γ).1 ?_
  exact (HomotopyGroup.surjective_map_congr rfl _ _).1 (surjective_map_counit T t n)

end TopCat
