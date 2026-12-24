/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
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
(`TopPair.isHomotopyCartesian_iff_bijective_relHomotopyGroupMap`). The second condition is about
`π₀`, and it does not follow from the first: relative homotopy sets do not see the path components
of `X` that miss `A`.

## Main declarations

* `TauCeti.BasedTopPair.pathSpaceHomeomorph`: the path space of a based pair is a homotopy fibre.
* `TauCeti.RelHomotopyGroup.homotopyFiberEquiv`, `TauCeti.RelHomotopyGroup.homotopyFiberEquiv_map`:
  relative homotopy sets are homotopy sets of the homotopy fibre, naturally.
* `TopPair.bijective_homotopyFiberMap_iff`: relative homotopy sets and homotopy fibres over
  arbitrary points of the ambient spaces.
* `TopPair.isHomotopyCartesian_iff_bijective_relHomotopyGroupMap`: the criterion for
  homotopy-cartesian squares.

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
def homotopyFiberBase : MappingPathFiber X.pair.map.hom (X.pair.map X.basepoint) :=
  MappingPathFiber.ofFiber X.pair.map.hom (X.pair.map X.basepoint) ⟨X.basepoint, rfl⟩

@[simp]
theorem homotopyFiberBase_val :
    X.homotopyFiberBase.val = (X.basepoint, ContinuousMap.const I (X.pair.map X.basepoint)) :=
  MappingPathFiber.ofFiber_val _ _ _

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
    rw [homotopyFiberMap_val, homotopyFiberBase_val, homotopyFiberBase_val]
    exact Prod.ext f.map_basepoint (ContinuousMap.ext fun _ ↦ f.fst_map_basepoint)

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

theorem homotopyFiberEquiv_mk (p : RelGenLoop N X) :
    homotopyFiberEquiv (mk p) = ⟦GenLoop.map X.pathSpaceHomeomorph.toContinuousMap (by simp)
      (RelGenLoop.pathSpaceHomeo p)⟧ := by
  rw [homotopyFiberEquiv, Equiv.trans_apply, pathSpaceEquiv_mk]
  exact HomotopyGroup.map_mk _ _ _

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

/-- A map of based pairs is bijective on `π_{n+1}` if and only if the induced map of homotopy
fibres of the inclusions is bijective on `π_n`. -/
theorem bijective_map_iff_homotopyFiberMap (f : X ⟶ Y) :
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

/-- A map of pairs `f : (X, A) → (Y, B)` as a map of based pairs, for a point `a` of `A` and its
image. -/
abbrev Hom.toBased (f : X ⟶ Y) (a : X.snd) :
    (⟨X, a⟩ : BasedTopPair.{u}) ⟶ ⟨Y, TopPair.Hom.snd f a⟩ :=
  ⟨f, rfl⟩

/-- A map of based pairs and its underlying map of pairs, based at the image of the base point,
induce bijections of relative homotopy sets simultaneously. The two targets have equal base points,
though not by definition. -/
theorem Hom.bijective_relHomotopyGroupMap_toBased_iff {X Y : BasedTopPair.{u}} (g : X ⟶ Y)
    {N : Type v} :
    Function.Bijective (RelHomotopyGroup.map (N := N)
      (Hom.toBased g.toTopPairHom X.basepoint)) ↔
      Function.Bijective (RelHomotopyGroup.map (N := N) g) := by
  have key {Q : TopPair.{u}} (f : X.pair ⟶ Q) {y : Q.snd} (hy : TopPair.Hom.snd f X.basepoint = y) :
      Function.Bijective (RelHomotopyGroup.map (N := N) (Hom.toBased f X.basepoint)) ↔
        Function.Bijective (RelHomotopyGroup.map (N := N) (⟨f, hy⟩ : X ⟶ ⟨Q, y⟩)) := by
    subst hy
    rfl
  exact key g.toTopPairHom g.map_basepoint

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
theorem bijective_homotopyFiberMap_iff (f : X ⟶ Y) {x : X.fst}
    (q : MappingPathFiber X.map.hom x) {N : Type v} [Finite N] :
    Function.Bijective (HomotopyGroup.map (N := N) (homotopyFiberMap f x)
      (rfl : homotopyFiberMap f x q = _)) ↔
      Function.Bijective (RelHomotopyGroup.map (N := N) (Hom.toBased f q.val.1)) := by
  -- Move the base point to the transport of the constant path at `a`.
  let q₀ := MappingPathFiber.ofFiber X.map.hom (X.map q.val.1) ⟨q.val.1, rfl⟩
  let ω : Path (X.map q.val.1) x := MappingPathFiber.toPath X.map.hom x q
  obtain ⟨γ⟩ : Joined (MappingPathFiber.transport X.map.hom ω q₀) q :=
    MappingPathFiber.joined_transport_toPath_ofFiber X.map.hom q
  have hw {Z : TopPair.{u}} {z z' : Z.fst} (ω : Path z z') :
      (MappingPathFiber.transport Z.map.hom ω).IsWeakHomotopyEquivalence := by
    convert (MappingPathFiber.transportHomotopyEquiv Z.map.hom ω).isWeakHomotopyEquivalence
    exact ContinuousMap.ext fun q ↦ (MappingPathFiber.transportHomotopyEquiv_apply _ ω q).symm
  have hsq : (MappingPathFiber.transport Y.map.hom (ω.map (TopPair.Hom.fst f).hom.continuous)).comp
      (homotopyFiberMap f (X.map q.val.1)) =
      (homotopyFiberMap f x).comp (MappingPathFiber.transport X.map.hom ω) :=
    (MappingPathFiber.map_comp_transport _ _ _ (CommSq.mk (Hom.w f)).hom_comp_eq.symm ω).symm
  rw [← ContinuousMap.bijective_map_iff_of_path _ γ,
    RelHomotopyGroup.bijective_map_iff_homotopyFiberMap]
  refine (and_congr ((hw ω).injective_map_iff_of_comp_eq (hw _) hsq N q₀)
    ((hw ω).surjective_map_iff_of_comp_eq (hw _) hsq N q₀)).trans ?_
  -- The base points of the two targets are equal by commutativity of the square of `f`.
  have key {k : Y.fst} (hk : TopPair.Hom.fst f (X.map q.val.1) = k)
      {r : MappingPathFiber Y.map.hom k}
      (hr : MappingPathFiber.map _ _ (CommSq.mk (Hom.w f)).hom_comp_eq.symm hk q₀ = r) :
      Function.Bijective (HomotopyGroup.map (N := N) (homotopyFiberMap f (X.map q.val.1))
        (rfl : homotopyFiberMap f _ q₀ = _)) ↔
      Function.Bijective (HomotopyGroup.map (N := N)
        (MappingPathFiber.map _ _ (CommSq.mk (Hom.w f)).hom_comp_eq.symm hk) hr) := by
    subst hk hr
    rfl
  exact key _ _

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
  (bijective_homotopyFiberMap_iff f ⟨(a, .const I (X.map a)), rfl, rfl⟩).1
    (((isHomotopyCartesian_iff_forall_homotopyFiberMap f).1 h (X.map a)).map_bijective N _)

/-- **Relative homotopy groups detect homotopy-cartesian squares.** A map of pairs
`f : (X, A) → (Y, B)` is a homotopy-cartesian square if and only if every point of `X` whose image
is joined to a point of `B` is joined to a point of `A`, and `f` induces bijections
`π_{n+1}(X, A, a) → π_{n+1}(Y, B, f a)` for all `n` and all points `a` of `A`. -/
theorem isHomotopyCartesian_iff_bijective_relHomotopyGroupMap (f : X ⟶ Y) :
    (CommSq.mk (Hom.w f)).IsHomotopyCartesian ↔
      (∀ (x : X.fst) (b : Y.snd), Joined (Y.map b) (TopPair.Hom.fst f x) →
        ∃ a : X.snd, Joined (X.map a) x) ∧
      ∀ (n : ℕ) (a : X.snd),
        Function.Bijective (RelHomotopyGroup.map (N := Fin n) (Hom.toBased f a)) := by
  refine ⟨fun h ↦ ⟨fun x b ⟨γ⟩ ↦ ?_, fun n a ↦
    bijective_relHomotopyGroupMap_of_isHomotopyCartesian h a (Fin n)⟩, fun ⟨h₀, h⟩ ↦
    (isHomotopyCartesian_iff_forall_homotopyFiberMap f).2 fun x ↦ ⟨fun q ↦ ?_, fun n q ↦
      (bijective_homotopyFiberMap_iff f q).2 (h n q.val.1)⟩⟩
  · obtain ⟨q, -⟩ := ((isHomotopyCartesian_iff_forall_homotopyFiberMap f).1 h x).exists_joined
      ⟨(b, γ.toContinuousMap), γ.source, γ.target⟩
    exact ⟨q.val.1, ⟨MappingPathFiber.toPath _ _ q⟩⟩
  · obtain ⟨a, ⟨γ⟩⟩ := h₀ x q.val.1 ⟨MappingPathFiber.toPath _ _ q⟩
    let q' : MappingPathFiber X.map.hom x := ⟨(a, γ.toContinuousMap), γ.source, γ.target⟩
    exact (homotopyFiberMap f x).exists_joined_of_surjective_homotopyGroupMap rfl
      ((bijective_homotopyFiberMap_iff f q').2 (h 0 a)).surjective q

end TopPair
