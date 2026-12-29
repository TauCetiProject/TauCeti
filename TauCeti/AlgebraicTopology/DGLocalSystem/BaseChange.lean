/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.WeakHomotopyEquivalence
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv
import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement

/-!
# The DG local system of a map of fibrations

A commutative square of continuous maps
```
E --h--> E'
|p       |p'
B --g--> B'
```
with `g b = b'` induces the map `(e, γ) ↦ (h e, g ∘ γ)` from the fibre `F'_p` over `b` of the
Moore-path replacement of `p` to the fibre `F'_{p'}` over `b'`
(`TauCeti.MooreReplacement.Fiber.squareMap`). It intertwines the actions of the Moore loops
through `Ω g : Ω_b B → Ω_{b'} B'`, so on chains it is a morphism
`C_*(F'_p) → g^* C_*(F'_{p'})` of DG local systems on `(B, b)`, from the DG local system of `p` to
the pullback of the DG local system of `p'` (restriction of scalars along `C_*(Ω g)`). Over the
identity of `B` it is the naturality morphism `TauCeti.fibrationLocalSystemMap` of maps over `B`.

When `p` and `p'` are Hurewicz fibrations and `h` restricts to a homotopy equivalence from the
fibre of `p` over `b` to the fibre of `p'` over `b'`, this morphism is a quasi-isomorphism: the
fibres of both replacements are homotopy equivalent to the fibres of `p` and `p'`, compatibly
with the map. In particular, for the base change `B ×_{B'} E' → B` of a Hurewicz fibration `p'`
along any map `g`, the DG local system of the base change is quasi-isomorphic to the pullback
along `g` of the DG local system of `p'`: pulling back fibrations and pulling back their DG local
systems agree up to quasi-isomorphism, so the coefficients of a pulled-back fibration in DG Morse
homology are computed from those of the original fibration.

For arbitrary maps `p` and `p'` the morphism is a quasi-isomorphism as soon as `h` and `g` are weak
homotopy equivalences, since the map of Moore-path fibres is then a weak homotopy equivalence. This
covers the base change of a Serre fibration along a weak homotopy equivalence, such as a CW
approximation of the base. The resulting change of base for index spectral sequences with
coefficients in the chains on the fibre is
`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSquareIso`, in
`TauCeti.AlgebraicTopology.DGLocalSystem.BaseChange.SpectralSequence`.

## Main definitions

* `TauCeti.fibrationLocalSystemSquareMap R h g hsq hg`: the morphism
  `C_*(F'_p) → g^* C_*(F'_{p'})` induced by a commutative square.
* `TauCeti.fibrationLocalSystemSquareMapRestrict R h g hsq hg`: the same morphism, into the
  unbundled restriction of scalars of `C_*(F'_{p'})`.
* `TauCeti.fibrationLocalSystemPullbackSndMap R p' g hg`: the morphism induced by the base change
  square of `p'` along `g`.

## Main results

* `TauCeti.fibrationLocalSystemSquareMap_id`, `TauCeti.fibrationLocalSystemSquareMap_comp`:
  over the identity of the base it is `TauCeti.fibrationLocalSystemMap`, and pasting squares
  composes the induced morphisms.
* `TauCeti.fibrationLocalSystemSquareMap_id_id`,
  `TauCeti.isQuasiIso_fibrationLocalSystemSquareMap_id_id`: the identity square induces the
  identification with the pullback along the identity, a quasi-isomorphism.
* `TauCeti.fibrationLocalSystemSquareMap_comp_pullback_map`: it is natural in maps over the two
  bases.
* `TauCeti.fibrationLocalSystemPullbackSndMap_comp_pullbackComp_hom_app`: the base-change square
  along a composite is the paste of a square over the first map and the base-change square along
  the second.
* `TauCeti.isQuasiIso_fibrationLocalSystemSquareMap`: for Hurewicz fibrations, it is a
  quasi-isomorphism when `h` is a homotopy equivalence on the fibres.
* `TauCeti.isQuasiIso_fibrationLocalSystemSquareMap_of_isWeakHomotopyEquivalence`: for arbitrary
  maps, it is a quasi-isomorphism when `h` and `g` are weak homotopy equivalences.
* `TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`: the DG local system of the base
  change of a Hurewicz fibration is quasi-isomorphic to the pullback of its DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open CategoryTheory MulOpposite ContinuousMap

namespace TauCeti

universe u

section SquareMap

variable {E E' B B' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] (R : Type*) [CommRing R] {p : C(E, B)} {p' : C(E', B')} {b : B} {b' : B'}

/-- The **morphism of DG local systems induced by a commutative square** `p' ∘ h = g ∘ p` with
`g b = b'`: the push-forward of chains along the map `(e, γ) ↦ (h e, g ∘ γ)` of the fibres of the
Moore-path replacements, from the DG local system of `p` at `b` to the pullback along `g` of the
DG local system of `p'` at `b'`. -/
def fibrationLocalSystemSquareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (hg : g b = b') :
    fibrationLocalSystem R p b ⟶
      (DGLocalSystem.pullback R g hg).obj (fibrationLocalSystem R p' b') :=
  DGRightModuleCat.restrictScalarsHomMk _
    (cubicalChainModuleLinearMap R (MooreReplacement.Fiber.squareMap h g hsq hg))
    (fun a x ↦ by
      rw [cubicalChainModuleLinearMap_op_smul_map _ (MooreLoopSpace.map g hg).toContinuousMap
        (fun ω y ↦ MooreReplacement.Fiber.squareMap_act h g hsq hg y ω), loopChainMap_apply])
    (fun _ _ hx ↦ cubicalChainModuleLinearMap_mem _ hx)
    (fun x ↦ (cubicalChainModuleDifferential_linearMap _ x).symm)

/-- The morphism induced by a commutative square is the push-forward of chains along the map of
fibres. -/
@[simp]
theorem restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply (h : C(E, E')) (g : C(B, B'))
    (hsq : p'.comp h = g.comp p) (hg : g b = b') (x : fibrationLocalSystem R p b) :
    DGRightModuleCat.restrictScalarsEquiv _ _ (fibrationLocalSystemSquareMap R h g hsq hg x) =
      cubicalChainModuleLinearMap (G' := MooreLoopSpace B' b') R
        (MooreReplacement.Fiber.squareMap h g hsq hg) x := by
  rw [fibrationLocalSystemSquareMap,
    DGRightModuleCat.restrictScalarsEquiv_restrictScalarsHomMk_apply]

/-- The morphism `TauCeti.fibrationLocalSystemSquareMap` of DG local systems induced by a
commutative square, read as a morphism of DG right modules into the unbundled restriction of
scalars of the DG local system of `p'`, the form in which twisted complexes take coefficients. -/
def fibrationLocalSystemSquareMapRestrict (h : C(E, E')) (g : C(B, B'))
    (hsq : p'.comp h = g.comp p) (hg : g b = b') :
    DGRightModuleHom
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R)
      ((cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' b')
        (MooreLoopSpace B' b') R).restrictScalars (loopChainMap R g hg)) :=
  fibrationLocalSystemSquareMap R h g hsq hg ≫
    (DGRightModuleCat.restrictScalarsObjIso (loopChainMap R g hg)
      (fibrationLocalSystem R p' b')).hom

/-- On underlying elements, `TauCeti.fibrationLocalSystemSquareMapRestrict` is the push-forward of
chains along the map of fibres. -/
@[simp]
theorem val_fibrationLocalSystemSquareMapRestrict_apply (h : C(E, E')) (g : C(B, B'))
    (hsq : p'.comp h = g.comp p) (hg : g b = b')
    (x : cubicalChainModule (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R) :
    (fibrationLocalSystemSquareMapRestrict R h g hsq hg x).val =
      cubicalChainModuleLinearMap R (MooreReplacement.Fiber.squareMap h g hsq hg) x := by
  unfold fibrationLocalSystemSquareMapRestrict
  rw [DGRightModuleCat.comp_apply, DGRightModuleCat.restrictScalarsObjIso_hom_apply]
  exact restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply R h g hsq hg x

/-- Under the identification of `P →₀ g^* C_*(F'_{p'})` with `P →₀ C_*(F'_{p'})`, pushing
coefficients forward along `TauCeti.fibrationLocalSystemSquareMapRestrict` is pushing them forward
along the map of fibres. -/
theorem mapRange_linearEquiv_mapRange_fibrationLocalSystemSquareMapRestrict {P : Type*}
    (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p) (hg : g b = b')
    (u : P →₀ cubicalChainModule (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R) :
    Finsupp.mapRange.linearEquiv (DGRightModule.RestrictScalars.linearEquiv (loopChainMap R g hg)
        (cubicalChainModule (MooreReplacement.Fiber p' b') (MooreLoopSpace B' b') R))
      (Finsupp.mapRange.linearMap
        ((fibrationLocalSystemSquareMapRestrict R h g hsq hg).toLinearMap.restrictScalars R) u) =
      Finsupp.mapRange.linearMap
        (cubicalChainModuleLinearMap R (MooreReplacement.Fiber.squareMap h g hsq hg)) u :=
  Finsupp.ext fun x ↦ by
    simp only [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
      Finsupp.mapRange.linearMap_apply, DGRightModule.RestrictScalars.linearEquiv_apply,
      LinearMap.restrictScalars_apply]
    exact val_fibrationLocalSystemSquareMapRestrict_apply R h g hsq hg (u x)

/-- `TauCeti.fibrationLocalSystemSquareMapRestrict` is a quasi-isomorphism when the morphism
`TauCeti.fibrationLocalSystemSquareMap` of DG local systems is one. -/
theorem isQuasiIso_fibrationLocalSystemSquareMapRestrict (h : C(E, E')) (g : C(B, B'))
    (hsq : p'.comp h = g.comp p) (hg : g b = b')
    (hF : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h g hsq hg)) :
    (fibrationLocalSystemSquareMapRestrict R h g hsq hg).IsQuasiIso := by
  unfold fibrationLocalSystemSquareMapRestrict
  exact hF.comp (DGRightModuleCat.isQuasiIso_of_isIso _)

/-- **Over the identity of the base**, the morphism induced by a commutative square is the
morphism `TauCeti.fibrationLocalSystemMap` of a map over `B`, read through the identification of
the pullback along the identity. -/
theorem fibrationLocalSystemSquareMap_id {q : C(E', B)} (h : C(E, E')) (hh : q.comp h = p) :
    fibrationLocalSystemSquareMap R (b := b) h (.id B) (by rw [ContinuousMap.id_comp, hh])
        (ContinuousMap.id_apply b) ≫
      (DGLocalSystem.pullbackId R).hom.app (fibrationLocalSystem R q b) =
      fibrationLocalSystemMap R h hh := by
  ext x
  -- `simp` does not close this goal, nor the one in `fibrationLocalSystemSquareMap_comp`: it
  -- leaves `DGRightModuleCat.comp_apply` unused, and even after rewriting with it, it does not
  -- fire `restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply` on the carrier of the
  -- pullback, so the chain of rewrites is spelled out.
  rw [DGRightModuleCat.comp_apply, DGLocalSystem.pullbackId_hom_app, DGRightModuleCat.comp_apply,
    DGRightModuleCat.restrictScalarsIdApp_hom_apply,
    DGRightModuleCat.restrictScalarsEquiv_eqToHom_apply (loopChainMap_id R),
    restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply, fibrationLocalSystemMap_apply,
    MooreReplacement.Fiber.squareMap_id h hh]

/-- **The identity square** of `p : E → B` induces the identification
`C_*(F'_p) ≅ id^* C_*(F'_p)` of `TauCeti.DGLocalSystem.pullbackId`. -/
theorem fibrationLocalSystemSquareMap_id_id :
    fibrationLocalSystemSquareMap R (b := b) (.id E) (.id B) (p := p) (p' := p)
        (by rw [ContinuousMap.comp_id, ContinuousMap.id_comp]) (ContinuousMap.id_apply b) =
      (DGLocalSystem.pullbackId R).inv.app (fibrationLocalSystem R p b) := by
  rw [← cancel_mono ((DGLocalSystem.pullbackId R).hom.app (fibrationLocalSystem R p b)),
    fibrationLocalSystemSquareMap_id R (.id E) (ContinuousMap.comp_id p),
    fibrationLocalSystemMap_id, Iso.inv_hom_id_app]
  rfl

/-- The morphism of DG local systems induced by the identity square of `p : E → B` is a
quasi-isomorphism, being an isomorphism (`TauCeti.fibrationLocalSystemSquareMap_id_id`). -/
theorem isQuasiIso_fibrationLocalSystemSquareMap_id_id :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R (b := b) (.id E) (.id B)
      (p := p) (p' := p) (by rw [ContinuousMap.comp_id, ContinuousMap.id_comp])
      (ContinuousMap.id_apply b)) := by
  rw [fibrationLocalSystemSquareMap_id_id]
  exact DGRightModuleCat.isQuasiIso_of_isIso _

/-- **Pasting two commutative squares** induces the composite of the induced morphisms, read
through the identification of the pullback along a composite with the composite of the pullbacks.
-/
theorem fibrationLocalSystemSquareMap_comp {E'' B'' : Type u} [TopologicalSpace E'']
    [TopologicalSpace B''] {p'' : C(E'', B'')} {b'' : B''} (h : C(E, E')) (g : C(B, B'))
    (h' : C(E', E'')) (g' : C(B', B'')) (hsq : p'.comp h = g.comp p)
    (hsq' : p''.comp h' = g'.comp p') (hg : g b = b') (hg' : g' b' = b'') :
    fibrationLocalSystemSquareMap R (h'.comp h) (g'.comp g)
        (by rw [← ContinuousMap.comp_assoc, hsq', ContinuousMap.comp_assoc, hsq,
          ContinuousMap.comp_assoc])
        (by rw [ContinuousMap.comp_apply, hg, hg']) ≫
      (DGLocalSystem.pullbackComp R g' g hg' hg).hom.app (fibrationLocalSystem R p'' b'') =
      fibrationLocalSystemSquareMap R h g hsq hg ≫
        (DGLocalSystem.pullback R g hg).map (fibrationLocalSystemSquareMap R h' g' hsq' hg') := by
  ext x
  apply (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) _).injective
  apply (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g' hg') _).injective
  rw [DGRightModuleCat.comp_apply, DGLocalSystem.pullbackComp_hom_app, DGRightModuleCat.comp_apply,
    DGRightModuleCat.restrictScalarsCompApp_hom_apply,
    DGRightModuleCat.restrictScalarsEquiv_eqToHom_apply (loopChainMap_comp R g' g hg' hg),
    restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply, DGRightModuleCat.comp_apply,
    DGRightModuleCat.restrictScalars_map_apply,
    restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply,
    restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply,
    MooreReplacement.Fiber.squareMap_comp h g h' g' hsq hsq' hg hg',
    cubicalChainModuleLinearMap_comp, LinearMap.comp_apply]

/-- **Naturality of the morphism of a commutative square in maps over the two bases.** Let
`p' ∘ h = g ∘ p` and `q' ∘ h' = g ∘ q` be commutative squares over the same map `g : B → B'`, and
let `l : E → D` over `B` and `l' : E' → D'` over `B'` satisfy `h' ∘ l = l' ∘ h`. Then the morphism
induced by the first square followed by the pullback along `g` of the morphism induced by `l'` is
the morphism induced by `l` followed by the one induced by the second square. -/
theorem fibrationLocalSystemSquareMap_comp_pullback_map {D D' : Type u} [TopologicalSpace D]
    [TopologicalSpace D'] {q : C(D, B)} {q' : C(D', B')} (h : C(E, E')) (g : C(B, B'))
    (hsq : p'.comp h = g.comp p) (hg : g b = b') (h' : C(D, D')) (hsq' : q'.comp h' = g.comp q)
    (l : C(E, D)) (hl : q.comp l = p) (l' : C(E', D')) (hl' : q'.comp l' = p')
    (hll' : h'.comp l = l'.comp h) :
    fibrationLocalSystemSquareMap R h g hsq hg ≫
        (DGLocalSystem.pullback R g hg).map (fibrationLocalSystemMap R l' hl') =
      fibrationLocalSystemMap R l hl ≫ fibrationLocalSystemSquareMap R h' g hsq' hg := by
  have hF : (MooreReplacement.Fiber.map (b := b') l' hl').comp
      (MooreReplacement.Fiber.squareMap h g hsq hg) =
        (MooreReplacement.Fiber.squareMap h' g hsq' hg).comp
          (MooreReplacement.Fiber.map l hl) :=
    ContinuousMap.ext fun x ↦ MooreReplacement.Fiber.ext (MooreReplacement.ext
      (by simpa using (DFunLike.congr_fun hll' x.val.point).symm) (by simp))
  ext x
  apply (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) _).injective
  rw [DGRightModuleCat.comp_apply, DGRightModuleCat.restrictScalars_map_apply,
    DGRightModuleCat.comp_apply, restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply,
    restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply, fibrationLocalSystemMap_apply,
    fibrationLocalSystemMap_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← cubicalChainModuleLinearMap_comp, ← cubicalChainModuleLinearMap_comp, hF]

/-- The morphism of DG local systems induced by the **base change square** of `p' : E' → B'`
along `g : B → B'`, from the DG local system at `b` of the base change `B ×_{B'} E' → B` to the
pullback along `g` of the DG local system of `p'` at `b'`. For a Hurewicz fibration `p'` it is a
quasi-isomorphism (`TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`). -/
abbrev fibrationLocalSystemPullbackSndMap (p' : C(E', B')) (g : C(B, B')) (hg : g b = b') :
    fibrationLocalSystem R (TopCat.pullbackFst (TopCat.ofHom g) (TopCat.ofHom p')).hom b ⟶
      (DGLocalSystem.pullback R g hg).obj (fibrationLocalSystem R p' b') :=
  fibrationLocalSystemSquareMap R (TopCat.pullbackSnd (TopCat.ofHom g) (TopCat.ofHom p')).hom g
    (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom g) (TopCat.ofHom p')) hg

/-- **Pasting a square with a base-change square.** Let `q : E → X` be a map, `φ : B → B'` and
`ψ : B' → X`, and let `h : B ×_X E → B' ×_X E` be a map of the base changes of `q` along `ψ ∘ φ`
and `ψ` lying over `φ` and commuting with the projections to `E`. Then the morphism of DG local
systems induced by the base-change square along `ψ ∘ φ`, read through
`TauCeti.DGLocalSystem.pullbackComp`, is the one induced by the square of `h` over `φ` followed by
the pullback along `φ` of the one induced by the base-change square along `ψ`. -/
theorem fibrationLocalSystemPullbackSndMap_comp_pullbackComp_hom_app {X : Type u}
    [TopologicalSpace X] {x : X} (q : C(E, X)) (ψ : C(B', X)) (φ : C(B, B')) (hψ : ψ b' = x)
    (hφ : φ b = b') (hχ : (ψ.comp φ) b = x)
    (h : TopCat.of {y : B × E // (ψ.comp φ) y.1 = q y.2} ⟶ TopCat.of {y : B' × E // ψ y.1 = q y.2})
    (hsq : (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom q)).hom.comp h.hom =
      φ.comp (TopCat.pullbackFst (TopCat.ofHom (ψ.comp φ)) (TopCat.ofHom q)).hom)
    (hh : h ≫ TopCat.pullbackSnd (TopCat.ofHom ψ) (TopCat.ofHom q) =
      TopCat.pullbackSnd (TopCat.ofHom (ψ.comp φ)) (TopCat.ofHom q)) :
    fibrationLocalSystemPullbackSndMap R q (ψ.comp φ) hχ ≫
        (DGLocalSystem.pullbackComp R ψ φ hψ hφ).hom.app (fibrationLocalSystem R q x) =
      fibrationLocalSystemSquareMap R h.hom φ hsq hφ ≫
        (DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemPullbackSndMap R q ψ hψ) := by
  -- The base-change square along `ψ ∘ φ` is the square of `pullbackSnd ψ ∘ h` over `ψ ∘ φ`, whose
  -- top map is `pullbackSnd (ψ ∘ φ)` only propositionally.
  have hcongr : ∀ (h₁ h₂ : C(TopCat.of {y : B × E // (ψ.comp φ) y.1 = q y.2}, E)) (_ : h₁ = h₂)
      hsq₁ hsq₂, fibrationLocalSystemSquareMap R (p := (TopCat.pullbackFst (TopCat.ofHom
        (ψ.comp φ)) (TopCat.ofHom q)).hom) (p' := q) h₁ (ψ.comp φ) hsq₁ hχ =
        fibrationLocalSystemSquareMap R h₂ (ψ.comp φ) hsq₂ hχ := by
    rintro _ _ rfl _ _
    rfl
  refine Eq.trans ?_ (fibrationLocalSystemSquareMap_comp R h.hom φ _ ψ hsq
    (TopCat.comp_pullbackSnd_eq_comp_pullbackFst _ _) hφ hψ)
  exact congrArg (· ≫ _) (hcongr _ _ (congrArg TopCat.Hom.hom hh).symm _ _)

end SquareMap

section QuasiIso

variable {E E' B B' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {R : Type u} [CommRing R] {p : C(E, B)} {p' : C(E', B')} {b : B}
  {b' : B'}

/-- **A map of Hurewicz fibrations that is a homotopy equivalence on the fibres induces a
quasi-isomorphism of DG local systems** `C_*(F'_p) → g^* C_*(F'_{p'})`. -/
theorem isQuasiIso_fibrationLocalSystemSquareMap (hp : IsHurewiczFibration.{u} p)
    (hp' : IsHurewiczFibration.{u} p') (h : C(E, E')) (g : C(B, B'))
    (hsq : p'.comp h = g.comp p) (hg : g b = b') (e : {x // p x = b} ≃ₕ {x // p' x = b'})
    (he : ∀ x, (e x : E') = h x) :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h g hsq hg) :=
  (MooreReplacement.Fiber.squareMapHomotopyEquiv_toFun hp hp' h g hsq hg e he ▸
    (MooreReplacement.Fiber.squareMapHomotopyEquiv hp hp' h g hsq hg e
      he).isWeakHomotopyEquivalence).isQuasiIso_restrictScalars_of_apply_eq _ _
    (restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply R h g hsq hg)

/-- **The DG local system of a base change is the pullback of the DG local system.** For a
Hurewicz fibration `p' : E' → B'` and any map `g : B → B'` with `g b = b'`, the morphism from the
DG local system at `b` of the base change `B ×_{B'} E' → B` to the pullback along `g` of the DG
local system of `p'` at `b'`, induced by the projection `B ×_{B'} E' → E'`, is a
quasi-isomorphism. -/
theorem isQuasiIso_fibrationLocalSystemPullbackSndMap (hp' : IsHurewiczFibration.{u} p')
    (g : C(B, B')) (hg : g b = b') :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemPullbackSndMap R p' g hg) := by
  subst hg
  exact isQuasiIso_fibrationLocalSystemSquareMap (hp'.pullback g) hp' _ g _ rfl
    (TopCat.homeoOfIso ((TopCat.ofHom p').fiberPullbackFstIso (TopCat.ofHom g) b)).toHomotopyEquiv
    fun x ↦ TopCat.Hom.fiberPullbackFstIso_hom_apply_coe (TopCat.ofHom p') (TopCat.ofHom g) b x

/-- **A square of weak homotopy equivalences induces a quasi-isomorphism of DG local systems**
`C_*(F'_p) → g^* C_*(F'_{p'})`, for `h : E → E'` and `g : B → B'` weak homotopy equivalences with
`p' ∘ h = g ∘ p`. No fibration hypothesis on `p` or `p'` is needed: the map of Moore-path fibres is
a weak homotopy equivalence (`TauCeti.MooreReplacement.Fiber.isWeakHomotopyEquivalence_squareMap`).
-/
theorem isQuasiIso_fibrationLocalSystemSquareMap_of_isWeakHomotopyEquivalence {h : C(E, E')}
    {g : C(B, B')} (hh : h.IsWeakHomotopyEquivalence) (hgw : g.IsWeakHomotopyEquivalence)
    (hsq : p'.comp h = g.comp p) (hg : g b = b') :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h g hsq hg) :=
  (MooreReplacement.Fiber.isWeakHomotopyEquivalence_squareMap hh hgw hsq
    hg).isQuasiIso_restrictScalars_of_apply_eq _ _
    (restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply R h g hsq hg)

end QuasiIso

end TauCeti

end
