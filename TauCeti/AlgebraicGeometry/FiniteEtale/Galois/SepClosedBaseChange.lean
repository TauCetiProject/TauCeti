/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Homomorphism
import TauCeti.AlgebraicGeometry.FiniteEtale.GeometricallyConnected
import TauCeti.AlgebraicGeometry.FiniteEtale.Proper
import TauCeti.AlgebraicGeometry.Geometrically.SepClosed
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Finite étale covers under extension of a separably closed base field

Let `k` be a separably closed field, `X` a scheme over `k` and `X' = X ×_k T` its product with a
`k`-scheme `T`, with projection `g : X' ⟶ X`. The main case is `T = Spec L` for a field extension
`L` of `k`, so that `X'` is the base change of `X` to `L`.

* If `T` is connected, base change of finite étale schemes along `g` is fully faithful
  (`TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackOfIsSepClosed`, in
  `TauCeti.AlgebraicGeometry.FiniteEtale.GeometricallyConnected`). So it is an equivalence as soon
  as it is essentially surjective.
* If `X` is connected, `π₁(X', x) → π₁(X, y)` is surjective, for every `T`: the geometric point `x`
  of `X'` lifts to the base change of `X` to the field of `x`, whose fundamental group already maps
  onto that of `X`.
* If every finite étale `X'`-scheme is the base change of a finite étale `X`-scheme, then
  `π₁(X', x) → π₁(X, y)` is bijective, whether or not `X` is connected. In that case, if `X'` is
  nonempty, `T` is connected, so that base change is an equivalence.

No finiteness hypothesis on `X` is needed and the characteristic is arbitrary. If `X` is proper
and `T = Spec L` for a separably closed extension field `L` of `k`, then every finite étale
`X'`-scheme is the base change of a finite étale `X`-scheme
(`TauCeti.FiniteEtaleScheme.essSurj_pullback_of_isProper`), so base change is an equivalence of
categories and `π₁(X', x) → π₁(X, y)` is bijective. For `k ⊆ L` algebraically closed of
characteristic zero the same holds for every `X` of finite type; that case is not proved here. It
fails for some non-proper `X` in positive characteristic.

`X'` is given by a cartesian square, so that the results apply to every model of the product.

## Main results

* `TauCeti.FiniteEtaleScheme.connectedSpace_of_essSurj_pullback`: if base change along `g` is
  essentially surjective and `X'` is nonempty, then `T` is connected.
* `TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isSepClosed_of_essSurj`: if base change along
  `g` is essentially surjective and `T` is connected, then it is an equivalence.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_surjective_of_isSepClosed`: surjectivity on `π₁`.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_bijective_of_isSepClosed_of_essSurj`: bijectivity on `π₁`
  when base change along `g` is essentially surjective.
* `TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isProper` and
  `TauCeti.FiniteEtaleScheme.mapAutFiber_bijective_of_isProper`: for `X` proper over `k`,
  base change to a separably closed extension field is an equivalence on finite étale schemes and an
  isomorphism on `π₁`.

## References

* A. Grothendieck, *SGA 1*, Exposé X, Corollary 1.8, and Exposé XIII, Corollary 3.2.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {k : Type u} [Field k] [IsSepClosed k] {T X X' : Scheme.{u}} {t : T ⟶ Spec (.of k)}
  {p : X ⟶ Spec (.of k)} {p' : X' ⟶ T} {g : X' ⟶ X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **Surjectivity on fundamental groups.** Let `X'` be the product of a connected scheme `X` over
a separably closed field `k` with a `k`-scheme, for instance the base change of `X` to a field
extension of `k`. Then `π₁(X', x) → π₁(X, y)` is surjective. -/
theorem mapAutFiber_surjective_of_isSepClosed [ConnectedSpace X] (H : IsPullback g p' p t)
    {x : Spec (.of Ω) ⟶ X'} {y : Spec (.of Ω) ⟶ X} (h : x ≫ g = y) :
    Function.Surjective (mapAutFiber g h) := by
  -- `X''` is the base change of `X` to `Ω`, and `x` factors through `q : X'' ⟶ X'`.
  let s : Spec (.of Ω) ⟶ Spec (.of k) := x ≫ p' ≫ t
  let q : Limits.pullback p s ⟶ X' :=
    H.lift (Limits.pullback.fst p s) (Limits.pullback.snd p s ≫ x ≫ p')
      (by simpa [s] using Limits.pullback.condition)
  let z : Spec (.of Ω) ⟶ Limits.pullback p s := Limits.pullback.lift y (𝟙 _)
    (by simp [s, ← h, H.w])
  have hq : q ≫ g = Limits.pullback.fst p s := H.lift_fst ..
  have hz : z ≫ q = x := H.hom_ext (by simp [z, hq, h]) (by simp [z, q])
  have : GeometricallyConnected s := geometricallyConnected_of_isSepClosed s
  have : GeometricallyConnected (q ≫ g) := hq ▸ inferInstance
  have : UniversallyOpen (q ≫ g) := hq ▸ inferInstance
  have hzy : z ≫ q ≫ g = y := by rw [reassoc_of% hz, h]
  refine .of_comp (g := mapAutFiber q hz) ?_
  rw [← ContinuousMonoidHom.coe_comp, ← mapAutFiber_comp q g hz h hzy]
  exact mapAutFiber_surjective_of_geometricallyConnected (q ≫ g) hzy

/-- Isomorphic finite étale schemes have the same image in the base. -/
private theorem range_hom_eq_of_iso {S : Scheme.{u}} {A B : FiniteEtaleScheme S} (e : A ≅ B) :
    Set.range A.obj.hom = Set.range B.obj.hom := by
  have h {A B : FiniteEtaleScheme S} (f : A ⟶ B) : Set.range A.obj.hom ⊆ Set.range B.obj.hom := by
    rintro _ ⟨a, rfl⟩
    exact ⟨f.hom.left a, by rw [← Scheme.Hom.comp_apply, Over.w]⟩
  exact (h e.hom).antisymm (h e.inv)

/-- **Connectedness from descent of finite étale covers.** Let `X'` be a nonempty product of two
schemes `X` and `T` over a field. If every finite étale `X'`-scheme is the base change of a finite
étale `X`-scheme, then `T` is connected. -/
theorem connectedSpace_of_essSurj_pullback {k : Type u} [Field k] {T X X' : Scheme.{u}}
    {t : T ⟶ Spec (.of k)} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ T} {g : X' ⟶ X}
    (H : IsPullback g p' p t) [(pullback g).EssSurj] [Nonempty X'] : ConnectedSpace T := by
  obtain ⟨x⟩ := ‹Nonempty X'›
  have : Nonempty T := ⟨p' x⟩
  suffices h : PreconnectedSpace T from { h with toNonempty := inferInstance }
  refine preconnectedSpace_iff_clopen.mpr fun D hD ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_
  -- The inverse image of an open and closed subset `D` of `T` is a finite étale `X'`-scheme. As it
  -- is a base change along `g`, it is the inverse image of a subset `C` of `X`.
  obtain ⟨C, hC⟩ : ∃ C : Set X, p' ⁻¹' D = g ⁻¹' C := by
    let U : X'.Opens := ⟨p' ⁻¹' D, hD.isOpen.preimage p'.continuous⟩
    have : IsClosedImmersion U.ι :=
      U.isClosedImmersion_ι_iff.mpr (hD.isClosed.preimage p'.continuous)
    let Y := (pullback g).objPreimage (ofHom U.ι)
    let e : (pullback g).obj Y ≅ ofHom U.ι := (pullback g).objObjPreimageIso _
    refine ⟨Set.range Y.obj.hom, ?_⟩
    rw [← Scheme.Pullback.range_snd_of_isPullback (isPullback_pullbackFst g Y),
      range_hom_eq_of_iso e, ofHom_obj]
    -- The structure morphism of `Over.mk U.ι` is `U.ι` by definition.
    exact (Scheme.Opens.range_ι U).symm
  -- Over the point `g x` of `X` there is a point of `X'` over every point of `T`.
  have key (τ : T) : ∃ z : X', g z = g x ∧ p' z = τ :=
    Scheme.exists_preimage_of_isPullback H (g x) τ (Subsingleton.elim _ _)
  obtain ⟨τ, hτ⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨z, hz, rfl⟩ := key τ
  have hx : g x ∈ C := hz ▸ hC.le hτ
  refine Set.eq_univ_of_forall fun τ' ↦ ?_
  obtain ⟨z', hz', rfl⟩ := key τ'
  exact hC.ge (Set.mem_preimage.mpr (hz'.symm ▸ hx))

/-- **Base change is an equivalence once finite étale covers descend.** Let `X'` be the product of a
scheme `X` over a separably closed field `k` with a connected `k`-scheme, for instance the base
change of `X` to a field extension of `k`. If every finite étale `X'`-scheme is the base change of a
finite étale `X`-scheme, then base change along `X' ⟶ X` is an equivalence on finite étale schemes.
If `X'` is nonempty, the second factor is automatically connected
(`connectedSpace_of_essSurj_pullback`). -/
theorem isEquivalence_pullback_of_isSepClosed_of_essSurj [ConnectedSpace T]
    (H : IsPullback g p' p t) [(pullback g).EssSurj] : (pullback g).IsEquivalence :=
  have := (fullyFaithfulPullbackOfIsSepClosed H).faithful
  have := (fullyFaithfulPullbackOfIsSepClosed H).full
  { }

/-- Let `X'` be the product of a scheme `X` over a separably closed field `k` with a `k`-scheme, for
instance the base change of `X` to a field extension of `k`. If every finite étale `X'`-scheme is
the base change of a finite étale `X`-scheme, then `π₁(X', x) → π₁(X, y)` is bijective. -/
theorem mapAutFiber_bijective_of_isSepClosed_of_essSurj (H : IsPullback g p' p t)
    [(pullback g).EssSurj] {x : Spec (.of Ω) ⟶ X'} {y : Spec (.of Ω) ⟶ X} (h : x ≫ g = y) :
    Function.Bijective (mapAutFiber g h) :=
  have : Nonempty X' := .map x inferInstance
  have := connectedSpace_of_essSurj_pullback H
  have := isEquivalence_pullback_of_isSepClosed_of_essSurj H
  mapAutFiber_bijective_of_isEquivalence g h

section Proper

variable {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K] [Algebra k K]
  {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p] {p' : X' ⟶ Spec (.of K)} {g : X' ⟶ X}

/-- **Finite étale covers of a proper scheme do not change under extension of a separably
closed base field.** Let `X` be proper over a separably closed field `k` and `X'` its base change to
a separably closed extension field `K`. Base change along `X' ⟶ X` is an equivalence between the
categories of finite étale schemes over `X` and over `X'`. The characteristic is arbitrary. -/
theorem isEquivalence_pullback_of_isProper (H : IsPullback g p' p (Spec.algebraMap k K)) :
    (pullback g).IsEquivalence :=
  have := essSurj_pullback_of_isProper H
  isEquivalence_pullback_of_isSepClosed_of_essSurj H

/-- **The fundamental group of a proper scheme does not change under extension of a separably
closed base field.** Let `X` be proper over a separably closed field `k` and `X'` its base change to
a separably closed extension field `K`. Then `π₁(X', x) → π₁(X, y)` is bijective. The characteristic
is arbitrary. -/
theorem mapAutFiber_bijective_of_isProper {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (H : IsPullback g p' p (Spec.algebraMap k K)) {x : Spec (.of Ω) ⟶ X'}
    {y : Spec (.of Ω) ⟶ X} (h : x ≫ g = y) : Function.Bijective (mapAutFiber g h) :=
  have := isEquivalence_pullback_of_isProper H
  mapAutFiber_bijective_of_isEquivalence g h

end Proper

end TauCeti.FiniteEtaleScheme
