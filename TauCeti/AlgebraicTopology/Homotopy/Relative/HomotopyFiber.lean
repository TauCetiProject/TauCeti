/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
public import TauCeti.Topology.Homotopy.MappingPath.Exact
public import TauCeti.Topology.Homotopy.MappingPath.Transport

/-!
# Relative homotopy groups and the homotopy fibre of the inclusion

For a based pair `(X, A, a₀)`, the space of paths in `X` from a point of `A` to `a₀` is the
homotopy fibre of the inclusion `A → X` over `a₀`
(`TauCeti.BasedTopPair.pathSpaceHomeomorph`). So the relative homotopy set `π_{n+1}(X, A, a₀)` is
`π_n` of that homotopy fibre (`TauCeti.RelHomotopyGroup.homotopyFiberEquiv`), naturally in the
pair (`TauCeti.RelHomotopyGroup.homotopyFiberEquiv_map`).

It follows that relative homotopy groups detect homotopy-cartesian squares. A map of pairs
`f : (X, A) → (Y, B)` is the commutative square

```
A -----> B
|        |
v        v
X -----> Y
```

and this square is homotopy-cartesian if and only if `f` induces bijections
`π_{n+1}(X, A, a) → π_{n+1}(Y, B, f a)` for all `n ≥ 0` and `a ∈ A`, and every point of `X` whose
image is joined by a path to a point of `B` is itself joined to a point of `A`
(`TopPair.isHomotopyCartesian_iff_exists_joined_and_bijective_relHomotopyGroupMap`). The second
condition is about `π₀`, and it does not follow from the first: relative homotopy sets do not see
the path components of `X` that miss `A`.

## Main declarations

* `TauCeti.BasedTopPair.pathSpaceHomeomorph`: the path space of a based pair is a homotopy fibre.
* `TauCeti.RelHomotopyGroup.homotopyFiberEquiv`, `TauCeti.RelHomotopyGroup.homotopyFiberEquiv_map`:
  relative homotopy sets are homotopy sets of the homotopy fibre, naturally.
* `TauCeti.BasedTopPair.homotopyFiberMap`: the map of homotopy fibres induced by a map of based
  pairs, functorial by `TauCeti.BasedTopPair.homotopyFiberMap_id` and
  `TauCeti.BasedTopPair.homotopyFiberMap_comp`.
* `TauCeti.RelHomotopyGroup.map_proj_homotopyFiberEquiv`,
  `TauCeti.RelHomotopyGroup.homotopyFiberEquiv_ofHomotopyGroup`: this identifies the exact sequence
  of the pair with that of the inclusion.
* `TauCeti.RelHomotopyGroup.homotopyFiberMulEquiv`: the same as a group isomorphism, for `n ≥ 1`.
* `TopPair.bijective_homotopyGroupMap_homotopyFiberMap_iff`: relative homotopy sets and homotopy
  fibres over arbitrary points of the ambient spaces.
* `TopPair.isHomotopyCartesian_iff_exists_joined_and_bijective_relHomotopyGroupMap`: the criterion
  for homotopy-cartesian squares.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.3, where relative homotopy groups are the homotopy groups of the homotopy fibre of the
  inclusion.
-/

public section

noncomputable section

universe u v

open CategoryTheory TauCeti
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

variable {X Y : BasedTopPair.{u}}

namespace BasedTopPair

variable (X) in
/-- The point of the homotopy fibre of the inclusion `A → X` over `a₀` given by `a₀` with the
constant path. -/
abbrev homotopyFiberBase : MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint) :=
  MappingPathFiber.ofFiber X.pair.map.hom (X.pair.map X.basepoint) ⟨X.basepoint, rfl⟩

variable (X) in
/-- The space of paths in `X` from a point of `A` to `a₀` is the homotopy fibre of the inclusion
`A → X` over `a₀`: the starting point in `A` is determined by the path. -/
def pathSpaceHomeomorph :
    X.pathSpace ≃ₜ MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint) :=
  have h₀ (γ : X.pathSpace) := (X.mem_pathSpace_iff.1 γ.property).1
  have hsymm (y : Set.range X.pair.map) :
      X.pair.map (X.pair.isEmbedding_map.toHomeomorph.symm y) = y :=
    congrArg Subtype.val (X.pair.isEmbedding_map.toHomeomorph.apply_symm_apply y)
  { toFun γ := ⟨(X.pair.isEmbedding_map.toHomeomorph.symm ⟨γ.val 0, h₀ γ⟩, γ.val),
      (hsymm ⟨γ.val 0, h₀ γ⟩).symm, (X.mem_pathSpace_iff.1 γ.property).2⟩
    invFun q := ⟨q.val.2, X.mem_pathSpace_iff.2 ⟨⟨q.val.1, q.property.1.symm⟩, q.property.2⟩⟩
    left_inv _ := rfl
    right_inv q := Subtype.ext <| Prod.ext
      (X.pair.isEmbedding_map.injective ((hsymm _).trans q.property.1)) rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

@[simp]
theorem map_pathSpaceHomeomorph_val_fst (γ : X.pathSpace) :
    X.pair.map (X.pathSpaceHomeomorph γ).val.1 = γ.val 0 :=
  (X.pathSpaceHomeomorph γ).property.1.symm

@[simp]
theorem pathSpaceHomeomorph_val_snd (γ : X.pathSpace) :
    (X.pathSpaceHomeomorph γ).val.2 = γ.val :=
  (rfl)

@[simp]
theorem pathSpaceHomeomorph_symm_val
    (q : MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint)) :
    (X.pathSpaceHomeomorph.symm q).val = q.val.2 :=
  (rfl)

@[simp]
theorem pathSpaceHomeomorph_pathSpaceBase :
    X.pathSpaceHomeomorph X.pathSpaceBase = X.homotopyFiberBase :=
  X.pathSpaceHomeomorph.symm.injective <| Subtype.ext <| by simp

/-- The map induced on the homotopy fibres of the inclusions by a map of based pairs. -/
def homotopyFiberMap (f : X ⟶ Y) :
    C(MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint),
      MappingPathFiber Y.pair.map.hom (Y.pair.map Y.basepoint)) :=
  MappingPathFiber.map (TopPair.Hom.snd f.toTopPairHom).hom (TopPair.Hom.fst f.toTopPairHom).hom
    (CommSq.mk (TopPair.Hom.w f.toTopPairHom)).hom_comp_eq.symm f.fst_map_basepoint

/-- The map of homotopy fibres induced by a map of based pairs is the map `MappingPathFiber.map` of
the commutative square of the underlying map of pairs. -/
theorem homotopyFiberMap_eq_map (f : X ⟶ Y) :
    homotopyFiberMap f = MappingPathFiber.map (TopPair.Hom.snd f.toTopPairHom).hom
      (TopPair.Hom.fst f.toTopPairHom).hom
      (CommSq.mk (TopPair.Hom.w f.toTopPairHom)).hom_comp_eq.symm f.fst_map_basepoint :=
  (rfl)

@[simp]
theorem homotopyFiberMap_val (f : X ⟶ Y)
    (q : MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint)) :
    (homotopyFiberMap f q).val = (TopPair.Hom.snd f.toTopPairHom q.val.1,
      (TopPair.Hom.fst f.toTopPairHom).hom.comp q.val.2) :=
  MappingPathFiber.map_val _ _ _ _ q

@[simp]
theorem homotopyFiberMap_base (f : X ⟶ Y) :
    homotopyFiberMap f X.homotopyFiberBase = Y.homotopyFiberBase :=
  Subtype.ext <| by
    rw [homotopyFiberMap_val, MappingPathFiber.ofFiber_val, MappingPathFiber.ofFiber_val]
    exact Prod.ext f.map_basepoint (ContinuousMap.ext fun _ ↦ f.fst_map_basepoint)

variable (X) in
/-- The identity of a based pair induces the identity of the homotopy fibre. -/
@[simp]
theorem homotopyFiberMap_id : homotopyFiberMap (𝟙 X) = .id _ :=
  ContinuousMap.ext fun q ↦ Subtype.ext <| by
    rw [homotopyFiberMap_val]
    simp [TopPair.Hom.snd]

/-- The map of homotopy fibres induced by a composite of maps of based pairs is the composite of the
induced maps. -/
theorem homotopyFiberMap_comp {Z : BasedTopPair.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homotopyFiberMap (f ≫ g) = (homotopyFiberMap g).comp (homotopyFiberMap f) :=
  ContinuousMap.ext fun q ↦ Subtype.ext <| by
    rw [homotopyFiberMap_val]
    simp [MorphismProperty.Comma.comp_left]

end BasedTopPair

namespace RelHomotopyGroup

variable {N : Type v}

/-- **Relative homotopy sets are homotopy sets of the homotopy fibre**: `π_{n+1}(X, A, a₀)` is
`π_n` of the homotopy fibre of the inclusion `A → X` over `a₀`, based at the constant path. -/
def homotopyFiberEquiv : RelHomotopyGroup N X ≃ HomotopyGroup N
    (MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint)) X.homotopyFiberBase :=
  pathSpaceEquiv.trans
    (HomotopyGroup.homeomorphEquivOfEq X.pathSpaceHomeomorph
      BasedTopPair.pathSpaceHomeomorph_pathSpaceBase)

@[simp]
theorem homotopyFiberEquiv_mk (p : RelGenLoop N X) :
    homotopyFiberEquiv (mk p) = ⟦GenLoop.map X.pathSpaceHomeomorph.toContinuousMap (by simp)
      (RelGenLoop.pathSpaceHomeo p)⟧ := by
  rw [homotopyFiberEquiv, Equiv.trans_apply, pathSpaceEquiv_mk]
  exact HomotopyGroup.map_mk _ _ _

@[simp]
theorem homotopyFiberEquiv_symm_mk
    (γ : Ω^ N (MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint)) X.homotopyFiberBase) :
    homotopyFiberEquiv.symm ⟦γ⟧ = mk (RelGenLoop.pathSpaceHomeo.symm
      (GenLoop.map X.pathSpaceHomeomorph.symm.toContinuousMap
        (by simp [Homeomorph.symm_apply_eq]) γ)) :=
  homotopyFiberEquiv.symm_apply_eq.2 <| by
    rw [homotopyFiberEquiv_mk, Homeomorph.apply_symm_apply]
    refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
    simp

/-- The identification of `π_{n+1}(X, A, a₀)` with `π_n` of the homotopy fibre of the inclusion is
natural in the based pair. -/
theorem homotopyFiberEquiv_map (f : X ⟶ Y) (a : RelHomotopyGroup N X) :
    homotopyFiberEquiv (map f a) = HomotopyGroup.map (BasedTopPair.homotopyFiberMap f)
      (BasedTopPair.homotopyFiberMap_base f) (homotopyFiberEquiv a) := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [map_mk, homotopyFiberEquiv_mk, homotopyFiberEquiv_mk, HomotopyGroup.map_mk]
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
  rw [GenLoop.map_apply, GenLoop.map_apply, GenLoop.map_apply]
  refine Y.pathSpaceHomeomorph.symm.injective (Subtype.ext (ContinuousMap.ext fun s ↦ ?_))
  simp

/-- The projection of the homotopy fibre of `A → X` to `A` induces the boundary map
`π_{n+1}(X, A, a₀) → π_n(A, a₀)` of the pair. -/
theorem map_proj_homotopyFiberEquiv (a : RelHomotopyGroup N X) :
    HomotopyGroup.map (MappingPathFiber.proj X.pair.map.hom (X.pair.map X.basepoint))
      (DFunLike.congr_fun (MappingPathFiber.proj_comp_ofFiber X.pair.map.hom _)
        ⟨X.basepoint, rfl⟩) (homotopyFiberEquiv a) = boundary a := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [homotopyFiberEquiv_mk, HomotopyGroup.map_mk, boundary_mk]
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ X.pair.isEmbedding_map.injective ?_)
  rw [RelGenLoop.map_boundary_apply]
  simp

/-- The map `π_{n+1}(X, a₀) → π_{n+1}(X, A, a₀)` corresponds to the boundary map
`TopCat.Hom.homotopyFiberBoundary` of the homotopy fibre of `A → X`. So `homotopyFiberEquiv`
identifies the exact sequence of the pair with that of the inclusion. -/
theorem homotopyFiberEquiv_ofHomotopyGroup [Finite N]
    (a : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint)) :
    homotopyFiberEquiv (ofHomotopyGroup a) =
      X.pair.map.homotopyFiberBoundary ⟨X.basepoint, rfl⟩ N a := by
  induction a using Quotient.inductionOn with | h γ => ?_
  rw [ofHomotopyGroup_mk, homotopyFiberEquiv_mk, TopCat.Hom.homotopyFiberBoundary_mk]
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ X.pathSpaceHomeomorph.symm.injective
    (Subtype.ext (ContinuousMap.ext fun s ↦ ?_)))
  simp

section Group

variable [DecidableEq N] [Nonempty N]

/-- For `n ≥ 1`, the identification of `π_{n+1}(X, A, a₀)` with `π_n` of the homotopy fibre of the
inclusion `A → X` as a group isomorphism. -/
def homotopyFiberMulEquiv : RelHomotopyGroup N X ≃* HomotopyGroup N
    (MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint)) X.homotopyFiberBase :=
  pathSpaceMulEquiv.trans
    (HomotopyGroup.homeomorphMulEquivOfEq X.pathSpaceHomeomorph
      BasedTopPair.pathSpaceHomeomorph_pathSpaceBase)

@[simp]
theorem homotopyFiberMulEquiv_apply (a : RelHomotopyGroup N X) :
    homotopyFiberMulEquiv a = homotopyFiberEquiv a := by
  rw [homotopyFiberMulEquiv, MulEquiv.trans_apply, pathSpaceMulEquiv_apply,
    HomotopyGroup.homeomorphMulEquivOfEq_apply, homotopyFiberEquiv, Equiv.trans_apply,
    HomotopyGroup.homeomorphEquivOfEq_apply]

@[simp]
theorem homotopyFiberMulEquiv_symm_apply (c : HomotopyGroup N
    (MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint)) X.homotopyFiberBase) :
    homotopyFiberMulEquiv.symm c = homotopyFiberEquiv.symm c :=
  homotopyFiberMulEquiv.symm_apply_eq.2 <| by
    rw [homotopyFiberMulEquiv_apply, Equiv.apply_symm_apply]

end Group

/-- A map of based pairs is bijective on `π_{n+1}` if and only if the induced map of homotopy
fibres of the inclusions is bijective on `π_n`. -/
theorem bijective_map_iff_bijective_homotopyGroupMap_homotopyFiberMap (f : X ⟶ Y) :
    Function.Bijective (map (N := N) f) ↔
      Function.Bijective (HomotopyGroup.map (N := N) (BasedTopPair.homotopyFiberMap f)
        (BasedTopPair.homotopyFiberMap_base f)) := by
  rw [← Function.Bijective.of_comp_iff' homotopyFiberEquiv.bijective,
    ← Function.Bijective.of_comp_iff _ (homotopyFiberEquiv (X := X)).bijective]
  exact iff_of_eq (congrArg _ (funext (homotopyFiberEquiv_map f)))

end RelHomotopyGroup

end TauCeti

/-! ### Homotopy-cartesian squares of pairs -/

namespace TopPair

variable {X Y : TopPair.{u}}

/-- The map of homotopy fibres of the inclusions, over `x` and `f x`, induced by a map of pairs
`f : (X, A) → (Y, B)`. -/
abbrev homotopyFiberMap (f : X ⟶ Y) (x : X.fst) :
    C(MappingPathFiber X.map.hom x, MappingPathFiber Y.map.hom (TopPair.Hom.fst f x)) :=
  MappingPathFiber.map (TopPair.Hom.snd f).hom (TopPair.Hom.fst f).hom
    (CommSq.mk (Hom.w f)).hom_comp_eq.symm rfl

/-- **Relative homotopy sets and homotopy fibres at a general point.** Let `f : (X, A) → (Y, B)` be
a map of pairs. The induced map from the homotopy fibre of `A → X` over `x` to that of `B → Y` over
`f x` is bijective on `π_N` at a point `(a, γ)` if and only if `f` induces a bijection from
`π_{n+1}(X, A, a)` to `π_{n+1}(Y, B, f a)`, where `n` is the cardinality of `N`. -/
theorem bijective_homotopyGroupMap_homotopyFiberMap_iff (f : X ⟶ Y) {x : X.fst}
    (q : MappingPathFiber X.map.hom x) {N : Type v} [Finite N] :
    Function.Bijective (HomotopyGroup.map (N := N) (homotopyFiberMap f x)
      (rfl : homotopyFiberMap f x q = _)) ↔
      Function.Bijective (RelHomotopyGroup.map (N := N) (Hom.toBased f q.val.1)) := by
  -- Move the base point to the transport of the constant path at `a`.
  let q₀ := MappingPathFiber.ofFiber X.map.hom (X.map q.val.1) ⟨q.val.1, rfl⟩
  let ω : Path (X.map q.val.1) x := MappingPathFiber.toPath X.map.hom x q
  let eX := MappingPathFiber.transportHomotopyEquiv X.map.hom ω
  let eY := MappingPathFiber.transportHomotopyEquiv Y.map.hom
    (ω.map (TopPair.Hom.fst f).hom.continuous)
  obtain ⟨γ⟩ : Joined (eX q₀) q := by
    rw [MappingPathFiber.transportHomotopyEquiv_apply]
    exact MappingPathFiber.joined_transport_toPath_ofFiber X.map.hom q
  have hsq : eY.toFun.comp (homotopyFiberMap f (X.map q.val.1)) =
      (homotopyFiberMap f x).comp eX.toFun :=
    ContinuousMap.ext fun r ↦ (MappingPathFiber.transportHomotopyEquiv_apply _ _ _).trans <|
      (DFunLike.congr_fun (MappingPathFiber.map_comp_transport _ _ _
        (CommSq.mk (Hom.w f)).hom_comp_eq.symm ω) r).symm.trans <|
      congrArg (homotopyFiberMap f x) (MappingPathFiber.transportHomotopyEquiv_apply _ ω r).symm
  rw [← ContinuousMap.bijective_map_iff_of_path _ γ,
    RelHomotopyGroup.bijective_map_iff_bijective_homotopyGroupMap_homotopyFiberMap]
  have hX := eX.isWeakHomotopyEquivalence
  have hY := eY.isWeakHomotopyEquivalence
  refine (and_congr (hX.injective_map_iff_of_comp_eq hY hsq N q₀)
    (hX.surjective_map_iff_of_comp_eq hY hsq N q₀)).trans ?_
  -- The base points of the two targets are equal by commutativity of the square of `f`.
  have key {k : Y.fst} (hk : TopPair.Hom.fst f (X.map q.val.1) = k)
      {m : C(MappingPathFiber X.map.hom (X.map q.val.1), MappingPathFiber Y.map.hom k)}
      (hm : m = MappingPathFiber.map _ _ (CommSq.mk (Hom.w f)).hom_comp_eq.symm hk)
      {r : MappingPathFiber Y.map.hom k} (hr : m q₀ = r) :
      Function.Bijective (HomotopyGroup.map (N := N) (homotopyFiberMap f (X.map q.val.1))
        (rfl : homotopyFiberMap f _ q₀ = _)) ↔
      Function.Bijective (HomotopyGroup.map (N := N) m hr) := by
    subst hk hm hr
    rfl
  exact key _ (BasedTopPair.homotopyFiberMap_eq_map (Hom.toBased f q.val.1)) _

/-- The square of a map of pairs `f : (X, A) → (Y, B)` is homotopy-cartesian if and only if `f`
induces weak homotopy equivalences of the homotopy fibres of the inclusions `A → X` and
`B → Y`. -/
theorem isHomotopyCartesian_iff_forall_homotopyFiberMap (f : X ⟶ Y) :
    (CommSq.mk (Hom.w f)).IsHomotopyCartesian ↔
      ∀ x : X.fst, (homotopyFiberMap f x).IsWeakHomotopyEquivalence :=
  (CommSq.isHomotopyCartesian_iff _).trans (isHomotopyCartesian_iff_forall_mappingPathFiber _)

/-- A map of pairs `f : (X, A) → (Y, B)` which is a homotopy-cartesian square induces bijections
`π_{n+1}(X, A, a) → π_{n+1}(Y, B, f a)`, where `n` is the cardinality of `N`. -/
theorem bijective_relHomotopyGroupMap_of_isHomotopyCartesian {f : X ⟶ Y}
    (h : (CommSq.mk (Hom.w f)).IsHomotopyCartesian) (a : X.snd) (N : Type v) [Finite N] :
    Function.Bijective (RelHomotopyGroup.map (N := N) (Hom.toBased f a)) :=
  (bijective_homotopyGroupMap_homotopyFiberMap_iff f ⟨(a, .const I (X.map a)), rfl, rfl⟩).1
    (((isHomotopyCartesian_iff_forall_homotopyFiberMap f).1 h (X.map a)).map_bijective N _)

/-- **Relative homotopy groups detect homotopy-cartesian squares.** A map of pairs
`f : (X, A) → (Y, B)` is a homotopy-cartesian square if and only if every point of `X` whose image
is joined to a point of `B` is joined to a point of `A`, and `f` induces bijections
`π_{n+1}(X, A, a) → π_{n+1}(Y, B, f a)` for all `n` and all points `a` of `A`. -/
theorem isHomotopyCartesian_iff_exists_joined_and_bijective_relHomotopyGroupMap (f : X ⟶ Y) :
    (CommSq.mk (Hom.w f)).IsHomotopyCartesian ↔
      (∀ (x : X.fst) (b : Y.snd), Joined (Y.map b) (TopPair.Hom.fst f x) →
        ∃ a : X.snd, Joined (X.map a) x) ∧
      ∀ (n : ℕ) (a : X.snd),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (Hom.toBased f a)) := by
  refine ⟨fun h ↦ ⟨fun x b ⟨γ⟩ ↦ ?_, fun n a ↦
    bijective_relHomotopyGroupMap_of_isHomotopyCartesian h a (Fin n)⟩, fun ⟨h₀, h⟩ ↦
    (isHomotopyCartesian_iff_forall_homotopyFiberMap f).2 fun x ↦ ⟨fun q ↦ ?_, fun n q ↦
      (bijective_homotopyGroupMap_homotopyFiberMap_iff f q).2 (h n q.val.1)⟩⟩
  · obtain ⟨q, -⟩ := ((isHomotopyCartesian_iff_forall_homotopyFiberMap f).1 h x).exists_joined
      ⟨(b, γ.toContinuousMap), γ.source, γ.target⟩
    exact ⟨q.val.1, ⟨MappingPathFiber.toPath _ _ q⟩⟩
  · obtain ⟨a, ⟨γ⟩⟩ := h₀ x q.val.1 ⟨MappingPathFiber.toPath _ _ q⟩
    let q' : MappingPathFiber X.map.hom x := ⟨(a, γ.toContinuousMap), γ.source, γ.target⟩
    exact (homotopyFiberMap f x).exists_joined_of_surjective_homotopyGroupMap rfl
      ((bijective_homotopyGroupMap_homotopyFiberMap_iff f q').2 (h 0 a)).surjective q

end TopPair
