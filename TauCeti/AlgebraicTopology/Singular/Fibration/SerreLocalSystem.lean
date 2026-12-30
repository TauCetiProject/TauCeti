/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalSystem
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.TopCat.Path
import TauCeti.CategoryTheory.MorphismProperty.Retract

/-!
# The local system of fibre homology of a Serre fibration

Let `p : E → B` be a Serre fibration (`TauCeti.TopCat.serreFibrations`). A Serre fibration need
not have a transport map between its fibres, but it has one on homology. For a path `γ` from `b₀`
to `b₁` in `B`, the base change `γ*E = {(t, e) | γ t = p e}` of `p` along `γ` is a Serre fibration
over the interval, and since the interval is contractible, the inclusions `e ↦ (0, e)` and
`e ↦ (1, e)` of the fibres over `b₀` and `b₁` into `γ*E` are weak homotopy equivalences. The
**transport** along `γ` (`TauCeti.TopCat.fiberHomologyTransport`) is the composite

`Hₙ(p⁻¹(b₀); M) ≅ Hₙ(γ*E; M) ≅ Hₙ(p⁻¹(b₁); M)`

of the isomorphisms they induce on singular homology with coefficients in a module `M`. It depends
only on the homotopy class of `γ` relative to its end points, sends constant paths to identities
and concatenations to composites, so `b ↦ Hₙ(p⁻¹(b); M)` is a local coefficient system on `B`
(`TauCeti.TopCat.serreFiberLocalSystem`), the local system of fibre homology of `p`. With path
transport as its monodromy, it is the coefficient system of the second page
`E²_{s,t} = H_s(B; H_t(F))` of the Serre spectral sequence of `p`.

All of this is a special case of transport over an arbitrary contractible parameter space `K`
(`TauCeti.TopCat.pullbackFiberTransport`): for a map `g : K → B` and points `k₀, k₁` of `K`, the
fibre inclusions `TopCat.Hom.pullbackFiberι` into the base change of `p` along `g` at `k₀` and `k₁`
are weak homotopy equivalences (`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackFiberι`). They
induce isomorphisms on homology, so they compose to a map between the homology of the fibres over
`g k₀` and `g k₁`. This transport is transitive, natural in maps of parameter spaces over `B` and
in maps of fibrations, and trivial along paths in `K` on which `g` is constant. Homotopy invariance
follows by taking for `K` the square, on which a homotopy of paths is defined.

When `p` has a lifting function `Λ`, so that it is a Hurewicz fibration with a transport map
`Λ.transport γ` between its fibres, the transport on homology is the map induced by
`Λ.transport γ` (`TauCeti.TopCat.fiberHomologyTransport_eq_singularHomologyMap_fiberTransport`):
the lifts of `γ` give a homotopy, in `γ*E`, from the inclusion of the fibre over `b₀` to the
transport followed by the inclusion of the fibre over `b₁`. So the local system of fibre homology
agrees with the one built from a lifting function
(`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`, against `TauCeti.fiberLocalSystem`),
naturally in maps of fibrations
(`CommSq.serreFiberLocalSystemMap_comp_serreFiberLocalSystemIsoFiberLocalSystem_hom`).

A map of Serre fibrations, that is, a commutative square from `p` to `p'` over `g : B → B'`, maps
the local system of fibre homology of `p` to the pullback along `g` of that of `p'`, acting on the
fibres by the maps it induces (`CategoryTheory.CommSq.serreFiberLocalSystemMap`). This is an
isomorphism when the maps of fibres are weak homotopy equivalences. For the base change
`B' ×_B E ⟶ B'` of `p` along any map `g : B' ⟶ B` they are homeomorphisms, so the local system of
fibre homology of the base change is the pullback along `g` of that of `p`
(`TauCeti.TopCat.serreFiberLocalSystemPullbackFstIso`), also after restriction to a subspace of
`B'` (`TauCeti.TopCat.serreFiberLocalSystemOnPullbackFstIso`). A linear map of coefficient
modules likewise maps the local system of fibre homology with coefficients in one to that with
coefficients in the other (`TauCeti.TopCat.serreFiberLocalSystemMapCoeff`). For a map `f` over the
identity of `B`, the morphism of local systems (`TauCeti.TopCat.serreFiberLocalSystemMapOver`) and
its restriction to a subspace `C ⊆ B` (`TauCeti.TopCat.serreFiberLocalSystemOnMap`) act on the
fibre over each point by the map induced by `f`; these are the coefficient maps of the cellular
chains of `C` under which the first page of the Serre spectral sequence is natural in `f`. The
identification of the local system of fibre homology of a base change with a pullback is natural in
such maps
(`TauCeti.TopCat.serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnPullbackFstIso_hom`).

Contractible parameter spaces also compare the fibres of `p` with larger parts of its total space. A
map `f` over `B` is a homology isomorphism on the base changes along a map `g : C ⟶ B` from a
contractible space exactly when it is one on the fibres over any given point `g c`
(`TauCeti.TopCat.isIso_singularHomologyMap_pullbackMapOfCompEq_iff`), and it is one on the fibres
over the points `g c` if it is one over a nonempty subset of `B` whose inclusion factors through `g`
(`TauCeti.TopCat.isIso_singularHomologyMap_preimageMap_singleton_of_comp_eq`).

## Main definitions

* `TauCeti.TopCat.pullbackFiberTransport`: transport on homology over a contractible parameter
  space.
* `TauCeti.TopCat.fiberHomologyTransport`: transport on homology along a path.
* `TauCeti.TopCat.serreFiberLocalSystem`: the local system `b ↦ Hₙ(p⁻¹(b); M)`.
* `TauCeti.TopCat.serreFiberLocalSystemOn`: its restriction, with coefficients `R`, to a subspace
  of the base.
* `CategoryTheory.CommSq.serreFiberLocalSystemMap`: the morphism of local systems induced by a map
  of Serre fibrations.
* `TauCeti.TopCat.serreFiberLocalSystemMapCoeff`: the morphism of local systems induced by a map of
  coefficient modules.
* `TauCeti.TopCat.serreFiberLocalSystemMapOver`: the morphism of local systems induced by a map of
  Serre fibrations over the base.
* `TauCeti.TopCat.serreFiberLocalSystemOnMap`: its restriction to a subspace of the base.
* `TauCeti.TopCat.serreFiberLocalSystemPullbackFstIso`,
  `TauCeti.TopCat.serreFiberLocalSystemOnPullbackFstIso`: the local system of fibre homology of a
  base change, on the whole base and on a subspace, is the pullback of that of `p`.

## Main results

* `TauCeti.TopCat.fiberHomologyTransport_congr`, `TauCeti.TopCat.fiberHomologyTransport_refl`,
  `TauCeti.TopCat.fiberHomologyTransport_trans`: transport is invariant under homotopy and
  functorial.
* `TauCeti.TopCat.fiberHomologyTransport_naturality`: transport is natural in maps of Serre
  fibrations.
* `TauCeti.TopCat.fiberHomologyTransport_naturality_coeff`: transport is natural in the
  coefficients.
* `TauCeti.TopCat.fiberHomologyTransport_map_eq_pullbackFiberTransport`: transport along the
  image of a path in a contractible space is transport over that space.
* `TauCeti.TopCat.fiberHomologyTransport_eq_singularHomologyMap_fiberTransport`: for a fibration
  with a lifting function, transport on homology is induced by the transport map.
* `TauCeti.TopCat.isIso_serreFiberLocalSystemOnMap`: a map over the base that is a weak homotopy
  equivalence on every fibre over `C` induces an isomorphism of local systems of fibre homology on
  `C`.
* `TauCeti.TopCat.isIso_singularHomologyMap_preimageMap_singleton_iff_of_joined`: whether a map over
  the base is a homology isomorphism on the fibres over a point depends only on the path component
  of the point.
* `TauCeti.TopCat.serreFiberLocalSystemMapOver_id`,
  `TauCeti.TopCat.serreFiberLocalSystemMapOver_comp_serreFiberLocalSystemMapOver`,
  `TauCeti.TopCat.serreFiberLocalSystemOnMap_id`,
  `TauCeti.TopCat.serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnMap`: the morphisms
  induced by maps over the base are functorial.
* `TauCeti.TopCat.serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnPullbackFstIso_hom`: the
  local system of fibre homology of a base change is the pullback of that of `p`, naturally in maps
  over the base.
* `CommSq.serreFiberLocalSystemMap_comp_serreFiberLocalSystemIsoFiberLocalSystem_hom`:
  the comparison with the local system of a lifting function is natural in maps of fibrations.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H (local coefficients) and Section 4.2 (fibrations).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.2.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology unitInterval

universe w u

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-! ### Fibre inclusions into a base change -/

section Pullback

variable {K : TopCat.{u}}

variable (hp : serreFibrations p)
include hp

variable {R : Type w} [Ring R] (M : ModuleCat.{u} R) (n : ℕ)

/-- Over a contractible base, the fibre inclusions into a base change of a Serre fibration induce
isomorphisms on singular homology with coefficients in any module. -/
theorem isIso_singularHomologyMap_pullbackFiberι [ContractibleSpace K]
    (g : K ⟶ B) {k : K} {b : B} (h : g k = b) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h)) :=
  (isWeakHomotopyEquivalence_pullbackFiberι hp g h).isIso_singularHomologyMap M n

/-- **Transport on homology over a contractible parameter space.** For a Serre fibration `p`, a map
`g : K ⟶ B` from a contractible space and points `k₀, k₁` of `K` over `b₀, b₁`, the map
`Hₙ(p⁻¹(b₀); M) → Hₙ(p⁻¹(b₁); M)` induced by the inclusion of the fibre over `b₀` into the base
change of `p` along `g` at `k₀`, followed by the inverse of the isomorphism induced by the inclusion
of the fibre over `b₁` at `k₁`. -/
def pullbackFiberTransport [ContractibleSpace K] (g : K ⟶ B)
    {k₀ k₁ : K} {b₀ b₁ : B} (h₀ : g k₀ = b₀) (h₁ : g k₁ = b₁) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₀) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₁) :=
  have := isIso_singularHomologyMap_pullbackFiberι hp M n g h₁
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h₀) ≫
    inv (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h₁))

variable [ContractibleSpace K]

/-- Transport followed by the fibre inclusion at the end point is the fibre inclusion at the
starting point. -/
@[reassoc (attr := simp)]
theorem pullbackFiberTransport_comp_map_pullbackFiberι (g : K ⟶ B)
    {k₀ k₁ : K} {b₀ b₁ : B} (h₀ : g k₀ = b₀) (h₁ : g k₁ = b₁) :
    pullbackFiberTransport hp M n g h₀ h₁ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h₁) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h₀) := by
  have := isIso_singularHomologyMap_pullbackFiberι hp M n g h₁
  simp [pullbackFiberTransport]

/-- **Characterization of transport.** Transport is the unique map which, followed by the fibre
inclusion at the end point, is the fibre inclusion at the starting point. -/
theorem eq_pullbackFiberTransport_iff (g : K ⟶ B) {k₀ k₁ : K}
    {b₀ b₁ : B} (h₀ : g k₀ = b₀) (h₁ : g k₁ = b₁)
    (f : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₀) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₁)) :
    f = pullbackFiberTransport hp M n g h₀ h₁ ↔
      f ≫ ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h₁) =
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h₀) := by
  have := isIso_singularHomologyMap_pullbackFiberι hp M n g h₁
  rw [← cancel_mono (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
    (p.pullbackFiberι g h₁)), pullbackFiberTransport_comp_map_pullbackFiberι]

/-- Transport from a point to itself is the identity. -/
@[simp]
theorem pullbackFiberTransport_self (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) : pullbackFiberTransport hp M n g h h = 𝟙 _ :=
  ((eq_pullbackFiberTransport_iff hp M n g h h _).2 (Category.id_comp _)).symm

/-- **Transport is transitive.** -/
@[reassoc (attr := simp)]
theorem pullbackFiberTransport_comp_pullbackFiberTransport (g : K ⟶ B)
    {k₀ k₁ k₂ : K} {b₀ b₁ b₂ : B} (h₀ : g k₀ = b₀) (h₁ : g k₁ = b₁) (h₂ : g k₂ = b₂) :
    pullbackFiberTransport hp M n g h₀ h₁ ≫ pullbackFiberTransport hp M n g h₁ h₂ =
      pullbackFiberTransport hp M n g h₀ h₂ :=
  (eq_pullbackFiberTransport_iff hp M n g h₀ h₂ _).2 (by simp)

/-- **Transport along a path on which the map to `B` is constant is the identity.** If `γ` is a path
from `k₀` to `k₁` in `K` which `g` maps to the point `b`, then transport from `k₀` to `k₁` is the
identity of the homology of the fibre over `b`: the fibre inclusions at `k₀` and `k₁` are homotopic
through the fibre inclusions at the points of `γ`. -/
theorem pullbackFiberTransport_eq_id (g : K ⟶ B) {k₀ k₁ : K} {b : B}
    (γ : Path k₀ k₁) (hγ : ∀ t, g (γ t) = b) (h₀ : g k₀ = b) (h₁ : g k₁ = b) :
    pullbackFiberTransport hp M n g h₀ h₁ = 𝟙 _ := by
  refine ((eq_pullbackFiberTransport_iff hp M n g h₀ h₁ _).2 ?_).symm
  rw [Category.id_comp]
  exact ((p.pullbackFiberιHomotopy g γ hγ h₀ h₁).congr_homologyMap_singularChainComplexFunctor
    M n).symm

/-- **Transport is natural in maps of Serre fibrations.** For a commutative square from `p` to `p'`
over `g_B : B ⟶ B'`, and a map `φ : K ⟶ K'` of contractible parameter spaces compatible with
`g : K ⟶ B` and `g' : K' ⟶ B'`, transport along `g` followed by the map of fibres over `b₁` is the
map of fibres over `b₀` followed by transport along `g'`. -/
@[reassoc]
theorem pullbackFiberTransport_naturality {E' B' K' : TopCat.{u}} {p' : E' ⟶ B'}
    [ContractibleSpace K'] {f : E ⟶ E'} {g_B : B ⟶ B'} (sq : CommSq f p p' g_B)
    (hp' : serreFibrations p') (g : K ⟶ B) (g' : K' ⟶ B') (φ : K ⟶ K')
    (hφ : φ ≫ g' = g ≫ g_B) {k₀ k₁ : K} {b₀ b₁ : B} (h₀ : g k₀ = b₀) (h₁ : g k₁ = b₁)
    (h₀' : g' (φ k₀) = g_B b₀) (h₁' : g' (φ k₁) = g_B b₁) :
    pullbackFiberTransport hp M n g h₀ h₁ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b₁) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b₀) ≫
        pullbackFiberTransport hp' M n g' h₀' h₁' := by
  have := isIso_singularHomologyMap_pullbackFiberι hp' M n g' h₁'
  -- On a fibre, the map of base changes acts by the map of fibres, at the image under `φ` of the
  -- base point.
  have hm {k : K} {b : B} (h : g k = b) (h' : g' (φ k) = g_B b) :
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b) ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p'.pullbackFiberι g' h') =
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h) ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
            (sq.pullbackMapOfCompEq φ hφ) := by
    rw [← Functor.map_comp, ← Functor.map_comp, sq.pullbackFiberι_comp_pullbackMapOfCompEq]
  rw [← cancel_mono (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
    (p'.pullbackFiberι g' h₁'))]
  simp only [Category.assoc, hm h₁ h₁', hm h₀ h₀', pullbackFiberTransport_comp_map_pullbackFiberι,
    pullbackFiberTransport_comp_map_pullbackFiberι_assoc]

/-- **Transport is natural in maps of parameter spaces.** If `φ : K' ⟶ K` lies over `B`, that is
`φ ≫ g = g'`, transport along `g'` from `k₀` to `k₁` is transport along `g` from `φ k₀` to
`φ k₁`, here written `k₀'` and `k₁'`. -/
theorem pullbackFiberTransport_comp_left {K' : TopCat.{u}} [ContractibleSpace K']
    (g : K ⟶ B) (g' : K' ⟶ B) (φ : K' ⟶ K) (hφ : φ ≫ g = g')
    {k₀ k₁ : K'} {k₀' k₁' : K} (hk₀ : φ k₀ = k₀') (hk₁ : φ k₁ = k₁') {b₀ b₁ : B}
    (h₀ : g' k₀ = b₀) (h₁ : g' k₁ = b₁) (h₀' : g k₀' = b₀) (h₁' : g k₁' = b₁) :
    pullbackFiberTransport hp M n g' h₀ h₁ = pullbackFiberTransport hp M n g h₀' h₁' := by
  subst hφ hk₀ hk₁
  -- This is naturality for the identity map of `p`.
  simpa using pullbackFiberTransport_naturality hp M n (CommSq.mk (by simp : 𝟙 E ≫ p = p ≫ 𝟙 B))
    hp (φ ≫ g) g φ (Category.comp_id _).symm h₀ h₁ h₀' h₁'

instance isIso_pullbackFiberTransport (g : K ⟶ B) {k₀ k₁ : K} {b₀ b₁ : B} (h₀ : g k₀ = b₀)
    (h₁ : g k₁ = b₁) : IsIso (pullbackFiberTransport hp M n g h₀ h₁) := by
  have := isIso_singularHomologyMap_pullbackFiberι hp M n g h₀
  have := isIso_singularHomologyMap_pullbackFiberι hp M n g h₁
  unfold pullbackFiberTransport
  infer_instance

/-- **Transport is natural in the coefficients.** Transport commutes with the maps induced on
homology by a linear map of coefficient modules. -/
@[reassoc]
theorem pullbackFiberTransport_naturality_coeff {M' : ModuleCat.{u} R} (ψ : M ⟶ M') (g : K ⟶ B)
    {k₀ k₁ : K} {b₀ b₁ : B} (h₀ : g k₀ = b₀) (h₁ : g k₁ = b₁) :
    pullbackFiberTransport hp M n g h₀ h₁ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (p.fiber b₁) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (p.fiber b₀) ≫
        pullbackFiberTransport hp M' n g h₀ h₁ := by
  have := isIso_singularHomologyMap_pullbackFiberι hp M' n g h₁
  -- At each endpoint, the coefficient map commutes with the map induced by the fibre inclusion.
  have hψ {k : K} {b : B} (h : g k = b) :
      ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (p.fiber b) ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M').map (p.pullbackFiberι g h) =
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (p.pullbackFiberι g h) ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app _ :=
    (NatTrans.naturality _ _).symm
  rw [← cancel_mono (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M').map
    (p.pullbackFiberι g h₁))]
  simp only [Category.assoc, hψ h₁, hψ h₀, pullbackFiberTransport_comp_map_pullbackFiberι,
    pullbackFiberTransport_comp_map_pullbackFiberι_assoc]

end Pullback

/-! ### Transport along paths -/

section Path

variable {b₀ b₁ b₂ : B}

variable (hp : serreFibrations p) {R : Type w} [Ring R] (M : ModuleCat.{u} R) (n : ℕ)
include hp

/-- **Transport on fibre homology along a path.** For a Serre fibration `p` and a path `γ` from
`b₀` to `b₁`, the isomorphism `Hₙ(p⁻¹(b₀); M) ≅ Hₙ(γ*E; M)` induced by the inclusion of the fibre
over `b₀` into the base change `γ*E` of `p` along `γ`, followed by the inverse of the isomorphism
`Hₙ(p⁻¹(b₁); M) ≅ Hₙ(γ*E; M)` induced by the inclusion of the fibre over `b₁`. -/
def fiberHomologyTransport (γ : Path b₀ b₁) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₀) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₁) :=
  pullbackFiberTransport hp M n (TopCat.pathEquiv.symm γ).hom (k₀ := 0) (k₁ := 1)
    (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁

/-- Transport along a path is transport over the interval, along the path seen as a map from
`TopCat.I`, from `0` to `1`. -/
lemma fiberHomologyTransport_eq_pullbackFiberTransport (γ : Path b₀ b₁) :
    fiberHomologyTransport hp M n γ =
      pullbackFiberTransport hp M n (TopCat.pathEquiv.symm γ).hom (k₀ := 0) (k₁ := 1)
        (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁ :=
  (rfl)

/-- **Characterization of transport along a path.** Transport along `γ` followed by the inclusion
of the fibre over `b₁` into `γ*E` is the inclusion of the fibre over `b₀`. -/
@[reassoc (attr := simp)]
theorem fiberHomologyTransport_comp_map_pullbackFiberι
    (γ : Path b₀ b₁) :
    fiberHomologyTransport hp M n γ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1)
            (TopCat.pathEquiv.symm γ).hom₁) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
        (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0)
          (TopCat.pathEquiv.symm γ).hom₀) := by
  rw [fiberHomologyTransport_eq_pullbackFiberTransport]
  exact pullbackFiberTransport_comp_map_pullbackFiberι hp M n _ _ _

/-- Transport along `γ` is the unique map which, followed by the inclusion of the fibre over `b₁`
into `γ*E`, is the inclusion of the fibre over `b₀`. -/
theorem eq_fiberHomologyTransport_iff (γ : Path b₀ b₁)
    (f : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₀) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b₁)) :
    f = fiberHomologyTransport hp M n γ ↔
      f ≫ ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1)
            (TopCat.pathEquiv.symm γ).hom₁) =
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0)
            (TopCat.pathEquiv.symm γ).hom₀) := by
  rw [fiberHomologyTransport_eq_pullbackFiberTransport]
  exact eq_pullbackFiberTransport_iff hp M n _ _ _ f

instance isIso_fiberHomologyTransport (γ : Path b₀ b₁) :
    IsIso (fiberHomologyTransport hp M n γ) := by
  rw [fiberHomologyTransport_eq_pullbackFiberTransport]
  infer_instance

/-- **Transport along the image of a path in a contractible space.** For `g : K ⟶ B` with `K`
contractible and a path `ε` from `k₀` to `k₁` in `K`, transport along the image of `ε` under `g` is
transport over `K` from `k₀` to `k₁`. -/
theorem fiberHomologyTransport_map_eq_pullbackFiberTransport {K : TopCat.{u}}
    [ContractibleSpace K] (g : K ⟶ B) {k₀ k₁ : K} (ε : Path k₀ k₁) :
    fiberHomologyTransport hp M n (ε.map g.hom.continuous) =
      pullbackFiberTransport hp M n g (rfl : g k₀ = g k₀) (rfl : g k₁ = g k₁) := by
  rw [fiberHomologyTransport_eq_pullbackFiberTransport]
  exact pullbackFiberTransport_comp_left hp M n g _ (TopCat.pathEquiv.symm ε).hom
    (TopCat.pathEquiv_symm_map_hom ε g).symm (TopCat.pathEquiv.symm ε).hom₀
    (TopCat.pathEquiv.symm ε).hom₁ _ _ _ _

/-- **Transport along a path is natural in the coefficients.** -/
@[reassoc]
theorem fiberHomologyTransport_naturality_coeff {M' : ModuleCat.{u} R} (ψ : M ⟶ M')
    (γ : Path b₀ b₁) :
    fiberHomologyTransport hp M n γ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (p.fiber b₁) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (p.fiber b₀) ≫
        fiberHomologyTransport hp M' n γ := by
  rw [fiberHomologyTransport_eq_pullbackFiberTransport,
    fiberHomologyTransport_eq_pullbackFiberTransport]
  exact pullbackFiberTransport_naturality_coeff hp M n ψ _ _ _

/-- **Transport along a constant path is the identity.** -/
@[simp]
theorem fiberHomologyTransport_refl (b : B) :
    fiberHomologyTransport hp M n (Path.refl b) = 𝟙 _ := by
  rw [fiberHomologyTransport_eq_pullbackFiberTransport]
  exact pullbackFiberTransport_eq_id hp M n (TopCat.pathEquiv.symm (Path.refl b)).hom (b := b)
    (TopCat.pathEquiv ⟨𝟙 _, rfl, rfl⟩)
    (fun _ ↦ by rw [TopCat.pathEquiv_symm_hom_apply, Path.refl_apply]) (by simp) (by simp)

/-- **Transport is invariant under homotopy of paths** relative to their end points. -/
theorem fiberHomologyTransport_congr {γ γ' : Path b₀ b₁}
    (h : γ.Homotopic γ') :
    fiberHomologyTransport hp M n γ = fiberHomologyTransport hp M n γ' := by
  obtain ⟨F⟩ := h
  -- Transport over the square on which `F` is defined: transport along `γ` and `γ'` is transport
  -- along its left and right edges, and transport along its bottom and top edges, on which `F` is
  -- constant, is the identity.
  have hl : fiberHomologyTransport hp M n γ =
      pullbackFiberTransport hp M n F.squareHom (F.squareHom_apply_source 0)
        (F.squareHom_apply_target 0) :=
    pullbackFiberTransport_comp_left hp M n F.squareHom _ (TopCat.squareVertical 0)
      (by simp) (TopCat.squareVertical_apply_zero 0) (TopCat.squareVertical_apply_one 0) _ _ _ _
  have hr : fiberHomologyTransport hp M n γ' =
      pullbackFiberTransport hp M n F.squareHom (F.squareHom_apply_source 1)
        (F.squareHom_apply_target 1) :=
    pullbackFiberTransport_comp_left hp M n F.squareHom _ (TopCat.squareVertical 1)
      (by simp) (TopCat.squareVertical_apply_zero 1) (TopCat.squareVertical_apply_one 1) _ _ _ _
  have hb := pullbackFiberTransport_eq_id hp M n F.squareHom
    (TopCat.squareHorizontal 0) (fun s ↦ by simpa using F.squareHom_apply_source s)
    (F.squareHom_apply_source 0) (F.squareHom_apply_source 1)
  have ht := pullbackFiberTransport_eq_id hp M n F.squareHom
    (TopCat.squareHorizontal 1) (fun s ↦ by simpa using F.squareHom_apply_target s)
    (F.squareHom_apply_target 0) (F.squareHom_apply_target 1)
  rw [hl, hr, ← Category.comp_id
      (pullbackFiberTransport hp M n F.squareHom _ (F.squareHom_apply_target 0)),
    ← ht, pullbackFiberTransport_comp_pullbackFiberTransport,
    ← pullbackFiberTransport_comp_pullbackFiberTransport hp M n F.squareHom _
      (F.squareHom_apply_source 1), hb, Category.id_comp]

/-- **Transport along a concatenation is the composite of the transports.** -/
@[simp]
theorem fiberHomologyTransport_trans (γ : Path b₀ b₁)
    (δ : Path b₁ b₂) :
    fiberHomologyTransport hp M n (γ.trans δ) =
      fiberHomologyTransport hp M n γ ≫ fiberHomologyTransport hp M n δ := by
  -- Transport over the interval along `γ.trans δ` passes through the midpoint, and its two halves
  -- are transport along `γ` and along `δ`.
  rw [fiberHomologyTransport_eq_pullbackFiberTransport,
    fiberHomologyTransport_eq_pullbackFiberTransport,
    fiberHomologyTransport_eq_pullbackFiberTransport,
    ← pullbackFiberTransport_comp_pullbackFiberTransport hp M n _ _
      (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ),
    pullbackFiberTransport_comp_left hp M n _ _ TopCat.I.firstHalf
      (TopCat.firstHalf_comp_pathEquiv_symm_trans_hom γ δ)
      TopCat.I.firstHalf_zero TopCat.I.firstHalf_one (TopCat.pathEquiv.symm γ).hom₀
      (TopCat.pathEquiv.symm γ).hom₁
      (TopCat.pathEquiv.symm (γ.trans δ)).hom₀ (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ),
    pullbackFiberTransport_comp_left hp M n _ _ TopCat.I.secondHalf
      (TopCat.secondHalf_comp_pathEquiv_symm_trans_hom γ δ)
      TopCat.I.secondHalf_zero TopCat.I.secondHalf_one (TopCat.pathEquiv.symm δ).hom₀
      (TopCat.pathEquiv.symm δ).hom₁
      (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ) (TopCat.pathEquiv.symm (γ.trans δ)).hom₁]

/-- **Transport along a path is natural in maps of Serre fibrations.** For a commutative square
from `p` to `p'` over `g : B ⟶ B'`, transport along `γ` followed by the map of fibres over `b₁` is
the map of fibres over `b₀` followed by transport along the image of `γ` under `g`. -/
@[reassoc]
theorem fiberHomologyTransport_naturality {E' B' : TopCat.{u}} {p' : E' ⟶ B'} {f : E ⟶ E'}
    {g : B ⟶ B'} (sq : CommSq f p p' g) (hp' : serreFibrations p') (γ : Path b₀ b₁) :
    fiberHomologyTransport hp M n γ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b₁) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b₀) ≫
        fiberHomologyTransport hp' M n (γ.map g.hom.continuous) :=
  pullbackFiberTransport_naturality hp M n sq hp' (TopCat.pathEquiv.symm γ).hom
    (TopCat.pathEquiv.symm (γ.map g.hom.continuous)).hom (𝟙 _)
    (by rw [Category.id_comp, TopCat.pathEquiv_symm_map_hom])
    (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁ (by simp) (by simp)

/-- **The local system of fibre homology of a Serre fibration** `b ↦ Hₙ(p⁻¹(b); M)`, with
singular homology with coefficients in a module `M`. The class of a path acts by transport along
it (`TauCeti.TopCat.fiberHomologyTransport`). -/
def serreFiberLocalSystem : LocalCoefficientSystem.{w, u, u} R B where
  obj b := ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b.as)
  map {b₀ b₁} := Quotient.lift (fun γ ↦ fiberHomologyTransport hp M n γ)
    (fun _ _ h ↦ fiberHomologyTransport_congr hp M n h)
  -- The identity of the fundamental groupoid is the class of the constant path
  -- (`FundamentalGroupoid.id_eq_path_refl`).
  map_id b := fiberHomologyTransport_refl hp M n b.as
  -- Composition in the fundamental groupoid is the class of the concatenation
  -- (`FundamentalGroupoid.comp_eq`), on which `Quotient.lift` evaluates by definition.
  map_comp f g := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    induction g using Path.Homotopic.Quotient.ind with | mk δ =>
    exact fiberHomologyTransport_trans hp M n γ δ

/-- The value of the local system of fibre homology at a point is the homology of the fibre over
it. -/
def serreFiberLocalSystemObjIso (b : FundamentalGroupoid B) :
    (serreFiberLocalSystem hp M n).obj b ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (p.fiber b.as) :=
  Iso.refl _

/-- The local system of fibre homology sends the class of a path to transport along it. -/
@[simp]
theorem serreFiberLocalSystem_map_mk {b₀ b₁ : FundamentalGroupoid B}
    (γ : Path b₀.as b₁.as) :
    (serreFiberLocalSystem hp M n).map (Path.Homotopic.Quotient.mk γ) =
      (serreFiberLocalSystemObjIso hp M n b₀).hom ≫ fiberHomologyTransport hp M n γ ≫
        (serreFiberLocalSystemObjIso hp M n b₁).inv := by
  simp only [serreFiberLocalSystemObjIso, Iso.refl_hom, Iso.refl_inv]
  -- `Quotient.lift` evaluates on the class of a path by definition.
  rfl

/-- **Functoriality of the local system of fibre homology in the coefficients.** A linear map
`ψ : M ⟶ M'` of coefficient modules induces a morphism of local systems of fibre homology, acting
on the fibre over each point by the map induced on homology by `ψ`. -/
def serreFiberLocalSystemMapCoeff {M' : ModuleCat.{u} R} (ψ : M ⟶ M') :
    serreFiberLocalSystem hp M n ⟶ serreFiberLocalSystem hp M' n where
  app b := (serreFiberLocalSystemObjIso hp M n b).hom ≫
    ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (p.fiber b.as) ≫
      (serreFiberLocalSystemObjIso hp M' n b).inv
  naturality {b₀ b₁} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    simp only [serreFiberLocalSystem_map_mk, Category.assoc, Iso.inv_hom_id_assoc,
      fiberHomologyTransport_naturality_coeff_assoc]

/-- On the fibre over `b`, the morphism of local systems induced by a map of coefficient modules is
the map it induces on the homology of the fibre. -/
@[simp]
theorem serreFiberLocalSystemMapCoeff_app {M' : ModuleCat.{u} R} (ψ : M ⟶ M')
    (b : FundamentalGroupoid B) :
    (serreFiberLocalSystemMapCoeff hp M n ψ).app b =
      (serreFiberLocalSystemObjIso hp M n b).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).map ψ).app (p.fiber b.as) ≫
          (serreFiberLocalSystemObjIso hp M' n b).inv :=
  (rfl)

/-- Changing coefficients along the identity is the identity morphism of local systems. -/
@[simp]
theorem serreFiberLocalSystemMapCoeff_id :
    serreFiberLocalSystemMapCoeff hp M n (𝟙 M) = 𝟙 _ := by
  ext b : 2
  simp

/-- Changing coefficients along a composite is the composite of the coefficient changes. -/
@[simp, reassoc]
theorem serreFiberLocalSystemMapCoeff_comp {M' M'' : ModuleCat.{u} R} (ψ : M ⟶ M')
    (ψ' : M' ⟶ M'') :
    serreFiberLocalSystemMapCoeff hp M n (ψ ≫ ψ') =
      serreFiberLocalSystemMapCoeff hp M n ψ ≫ serreFiberLocalSystemMapCoeff hp M' n ψ' := by
  ext b : 2
  simp

/-! ### Comparison with the transport of a lifting function -/

/-- **Transport on homology is induced by the transport of a lifting function.** If the Serre
fibration `p` has a lifting function `Λ`, transport along `γ` on the homology of the fibres is the
map induced by the transport map `Λ.transport γ`: the lifts of `γ` from the points of the fibre over
`b₀` form a homotopy, in `γ*E`, from the inclusion of that fibre to the transport followed by the
inclusion of the fibre over `b₁`. -/
theorem fiberHomologyTransport_eq_singularHomologyMap_fiberTransport
    (Λ : LiftingFunction p.hom) (γ : Path b₀ b₁) :
    fiberHomologyTransport hp M n γ =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (fiberTransport Λ γ) := by
  refine ((eq_fiberHomologyTransport_iff hp M n γ _).2 ?_).symm
  rw [← Functor.map_comp]
  exact ((pullbackFiberιHomotopyFiberTransport Λ γ).congr_homologyMap_singularChainComplexFunctor
    M n).symm

/-- **The local system of fibre homology agrees with the one of a lifting function.** For a Serre
fibration with a lifting function `Λ`, the local system `b ↦ Hₙ(p⁻¹(b); k)` of simplicial singular
homology with coefficients in a ring `k` is isomorphic, through the comparison of simplicial and
cubical singular homology, to `TauCeti.fiberLocalSystem Λ k n`, built from the transport maps of
`Λ` on normalized cubical chains. -/
def serreFiberLocalSystemIsoFiberLocalSystem
    (Λ : LiftingFunction p.hom) (k : Type u) [Ring k] :
    serreFiberLocalSystem hp (ModuleCat.of k k) n ≅ fiberLocalSystem Λ k n :=
  NatIso.ofComponents
    (fun b ↦ serreFiberLocalSystemObjIso hp _ n b ≪≫ (fiberLocalSystemSingularObjIso Λ k n b).symm)
    fun {b₀ b₁} q ↦ by
      induction q using Path.Homotopic.Quotient.ind with | mk γ =>
      rw [serreFiberLocalSystem_map_mk, fiberLocalSystem_map_mk_singular,
        fiberHomologyTransport_eq_singularHomologyMap_fiberTransport hp _ n Λ]
      -- `serreFiberLocalSystemObjIso` is the identity, and the map induced on
      -- `singularHomologyFunctor` is by definition the map induced on the homology of
      -- `singularChains`; `rw` cannot see through either, so `change` states both sides on the
      -- homology of `singularChains`.
      change HomologicalComplex.homologyMap ((singularChains k).map (fiberTransport Λ γ)) n ≫
          (fiberLocalSystemSingularObjIso Λ k n b₁).inv =
        (fiberLocalSystemSingularObjIso Λ k n b₀).inv ≫
          (fiberLocalSystemSingularObjIso Λ k n b₀).hom ≫
          HomologicalComplex.homologyMap ((singularChains k).map (fiberTransport Λ γ)) n ≫
          (fiberLocalSystemSingularObjIso Λ k n b₁).inv
      rw [Iso.inv_hom_id_assoc]

/-- The components of `TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem` are the
comparisons of simplicial and cubical singular homology of the fibres. -/
@[simp]
theorem serreFiberLocalSystemIsoFiberLocalSystem_hom_app
    (Λ : LiftingFunction p.hom) (k : Type u) [Ring k] (b : FundamentalGroupoid B) :
    (serreFiberLocalSystemIsoFiberLocalSystem hp n Λ k).hom.app b =
      (serreFiberLocalSystemObjIso hp _ n b).hom ≫ (fiberLocalSystemSingularObjIso Λ k n b).inv :=
  (rfl)

end Path

section Restriction

variable (C : Set B) (R : Type u) [Ring R] (hp : serreFibrations p)

/-- The local system of fibre homology `b ↦ Hq(p⁻¹(b); R)` of a Serre fibration `p`, restricted to
a subspace `C ⊆ B`. -/
abbrev serreFiberLocalSystemOn (q : ℕ) : LocalCoefficientSystem.{u, u, u} R (TopCat.of C) :=
  (LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj
    (serreFiberLocalSystem hp (ModuleCat.of R R) q)

end Restriction

end TauCeti.TopCat

/-! ### Maps of Serre fibrations -/

namespace CategoryTheory.CommSq

open TauCeti TauCeti.TopCat

variable {E B E' B' : TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'}
  (sq : CommSq f p p' g) (hp : serreFibrations p) (hp' : serreFibrations p') {R : Type w} [Ring R]
  (M : ModuleCat.{u} R) (n : ℕ)

/-- **Functoriality of the local system of fibre homology in maps of Serre fibrations.** A
commutative square from `p` to `p'` over `g` maps the local system of fibre homology of `p` to the
pullback along `g` of that of `p'`, acting on the fibre over each point by the map induced by
`CommSq.fiberMap`. -/
def serreFiberLocalSystemMap :
    serreFiberLocalSystem hp M n ⟶
      (LocalCoefficientSystem.pullback g.hom).obj (serreFiberLocalSystem hp' M n) where
  app b :=
    (serreFiberLocalSystemObjIso hp M n b).hom ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b.as) ≫
      (serreFiberLocalSystemObjIso hp' M n (.mk (g b.as))).inv
  naturality {b₀ b₁} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    -- The pulled-back functor agrees with `serreFiberLocalSystem hp' M n` on `.mk (g b.as)` only
    -- up to unfolding `FundamentalGroupoid.map`, so `change` aligns the endpoints before `rw`.
    change (serreFiberLocalSystem hp M n).map (Path.Homotopic.Quotient.mk γ) ≫
        ((serreFiberLocalSystemObjIso hp M n b₁).hom ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b₁.as) ≫
          (serreFiberLocalSystemObjIso hp' M n (.mk (g b₁.as))).inv) =
      ((serreFiberLocalSystemObjIso hp M n b₀).hom ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b₀.as) ≫
          (serreFiberLocalSystemObjIso hp' M n (.mk (g b₀.as))).inv) ≫
        (serreFiberLocalSystem hp' M n).map
          (Path.Homotopic.Quotient.mk (γ.map g.hom.continuous))
    rw [serreFiberLocalSystem_map_mk, serreFiberLocalSystem_map_mk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact fiberHomologyTransport_naturality hp M n sq hp' γ

/-- On the fibre over `b`, the map of local systems induced by a map of Serre fibrations is the map
induced on homology by the map of fibres. -/
@[simp]
theorem serreFiberLocalSystemMap_app (b : FundamentalGroupoid B) :
    (sq.serreFiberLocalSystemMap hp hp' M n).app b =
      (serreFiberLocalSystemObjIso hp M n b).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b.as) ≫
        (serreFiberLocalSystemObjIso hp' M n (.mk (g b.as))).inv :=
  (rfl)

/-- When a map of Serre fibrations induces weak homotopy equivalences of all fibres, as for the
base change of a Serre fibration along any map, the induced map of local systems of fibre homology
is an isomorphism. -/
theorem isIso_serreFiberLocalSystemMap (h : ∀ b, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence) :
    IsIso (sq.serreFiberLocalSystemMap hp hp' M n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  have := (h b.as).isIso_singularHomologyMap M n
  -- Unfold `app b` across the definitional equality `(FundamentalGroupoid.map g.hom).obj b =
  -- .mk (g b.as)` so each factor's domain and codomain match at reducible transparency.
  change IsIso ((serreFiberLocalSystemObjIso hp M n b).hom ≫
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (sq.fiberMap b.as) ≫
    (serreFiberLocalSystemObjIso hp' M n (.mk (g b.as))).inv)
  infer_instance

/-- **The comparison with the local system of a lifting function is natural in maps of
fibrations.** For Serre fibrations `p` and `p'` with lifting functions `Λ` and `Λ'`, the
identifications `TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem` of the local systems of
simplicial and cubical fibre homology carry the morphism of local systems induced by a commutative
square from `p` to `p'` on simplicial homology (`CategoryTheory.CommSq.serreFiberLocalSystemMap`) to
the one it induces on cubical homology (`CategoryTheory.CommSq.fiberLocalSystemMap`). -/
@[reassoc]
theorem serreFiberLocalSystemMap_comp_serreFiberLocalSystemIsoFiberLocalSystem_hom
    (Λ : LiftingFunction p.hom) (Λ' : LiftingFunction p'.hom) (k : Type u) [Ring k] :
    sq.serreFiberLocalSystemMap hp hp' (ModuleCat.of k k) n ≫
        (LocalCoefficientSystem.pullback g.hom).map
          (serreFiberLocalSystemIsoFiberLocalSystem hp' n Λ' k).hom =
      (serreFiberLocalSystemIsoFiberLocalSystem hp n Λ k).hom ≫
        sq.fiberLocalSystemMap Λ Λ' k n := by
  ext b x
  apply (fiberLocalSystemSingularObjIso Λ' k n (.mk (g b.as))).toLinearEquiv.injective
  -- The fibre of the pulled-back local systems at `b` is the fibre at `.mk (g b.as)` only up to
  -- unfolding `FundamentalGroupoid.map`, so `change` states both sides at that point.
  change (fiberLocalSystemSingularObjIso Λ' k n (.mk (g b.as))).hom
        ((serreFiberLocalSystemIsoFiberLocalSystem hp' n Λ' k).hom.app (.mk (g b.as))
          ((sq.serreFiberLocalSystemMap hp hp' (ModuleCat.of k k) n).app b x)) =
      (fiberLocalSystemSingularObjIso Λ' k n (.mk (g b.as))).hom
        ((sq.fiberLocalSystemMap Λ Λ' k n).app b
          ((serreFiberLocalSystemIsoFiberLocalSystem hp n Λ k).hom.app b x))
  rw [sq.fiberLocalSystemSingularObjIso_hom_fiberLocalSystemMap_app]
  -- `serreFiberLocalSystemObjIso` is the identity, the components of the comparison
  -- `serreFiberLocalSystemIsoFiberLocalSystem` invert `fiberLocalSystemSingularObjIso`, and the
  -- map induced on `singularHomologyFunctor` is by definition the map induced on the homology of
  -- `singularChains`.
  change (fiberLocalSystemSingularObjIso Λ' k n (.mk (g b.as))).hom
        ((fiberLocalSystemSingularObjIso Λ' k n (.mk (g b.as))).inv
          (ContinuousMap.singularHomologyMap k n (sq.fiberMap b.as).hom x)) =
      ContinuousMap.singularHomologyMap k n (sq.fiberMap b.as).hom
        ((fiberLocalSystemSingularObjIso Λ k n b).hom
          ((fiberLocalSystemSingularObjIso Λ k n b).inv x))
  rw [Iso.inv_hom_id_apply]
  exact congrArg _ (Iso.inv_hom_id_apply (fiberLocalSystemSingularObjIso Λ k n b) x).symm

end CategoryTheory.CommSq

/-! ### Maps of Serre fibrations over the base -/

namespace TauCeti.TopCat

variable {E E' B : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}
  (hp : serreFibrations p) (hp' : serreFibrations p') {R : Type w} [Ring R] (M : ModuleCat.{u} R)

/-- **The morphism of local systems of fibre homology induced by a map over the base.** A map
`f : E ⟶ E'` with `f ≫ p' = p` between Serre fibrations over `B` maps the local system
`b ↦ Hq(p⁻¹(b); M)` of `p` to that of `p'`, acting on the fibre over each point `b` by the map
induced by the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f`
(`TauCeti.TopCat.serreFiberLocalSystemMapOver_app`). It is
`CategoryTheory.CommSq.serreFiberLocalSystemMap` for the square of `f` over the identity of `B`,
read through the identification of the pullback along the identity. -/
def serreFiberLocalSystemMapOver (hf : f ≫ p' = p) (q : ℕ) :
    serreFiberLocalSystem hp M q ⟶ serreFiberLocalSystem hp' M q :=
  (CommSq.mk (hf.trans (Category.comp_id p).symm)).serreFiberLocalSystemMap hp hp' M q ≫
    (LocalCoefficientSystem.pullbackIdIso B).hom.app (serreFiberLocalSystem hp' M q)

/-- `TauCeti.TopCat.serreFiberLocalSystemMapOver` is the morphism
`CategoryTheory.CommSq.serreFiberLocalSystemMap` of the square of `f` over the identity of `B`,
followed by the identification of the pullback along the identity. -/
theorem serreFiberLocalSystemMapOver_def (hf : f ≫ p' = p) (q : ℕ) :
    serreFiberLocalSystemMapOver hp hp' M hf q =
      (CommSq.mk (hf.trans (Category.comp_id p).symm)).serreFiberLocalSystemMap hp hp' M q ≫
        (LocalCoefficientSystem.pullbackIdIso B).hom.app (serreFiberLocalSystem hp' M q) :=
  (rfl)

/-- On the fibre over `b`, the morphism of local systems of fibre homology induced by a map `f`
over the base is the map induced on homology by the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f`. -/
@[simp]
theorem serreFiberLocalSystemMapOver_app (hf : f ≫ p' = p) (q : ℕ) (b : FundamentalGroupoid B) :
    (serreFiberLocalSystemMapOver hp hp' M hf q).app b =
      (serreFiberLocalSystemObjIso hp M q b).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map (f.preimageMap hf {b.as}) ≫
        (serreFiberLocalSystemObjIso hp' M q b).inv := by
  rw [serreFiberLocalSystemMapOver_def, NatTrans.comp_app, CommSq.serreFiberLocalSystemMap_app,
    LocalCoefficientSystem.pullbackIdIso_hom_app_app, CommSq.fiberMap_eq_preimageMap _ hf]
  -- The trailing identity is on the fibre of the pullback of the local system of `p'` along
  -- `𝟙 B`, which is the fibre of `p'` over the same point only up to unfolding the pullback, so
  -- `rw [Category.comp_id]` does not see it and the identity is removed definitionally.
  exact Category.comp_id _

/-- The identity of `E` induces the identity morphism of local systems of fibre homology. -/
@[simp]
theorem serreFiberLocalSystemMapOver_id (q : ℕ) :
    serreFiberLocalSystemMapOver hp hp M (f := 𝟙 E) (Category.id_comp p) q = 𝟙 _ := by
  ext b : 2
  rw [serreFiberLocalSystemMapOver_app, TopCat.Hom.preimageMap_id, CategoryTheory.Functor.map_id]
  -- The `serreFiberLocalSystemObjIso` factors are identities, on fibres of the local systems that
  -- are those of the singular homology functor only up to unfolding, so `Category.id_comp` cannot
  -- remove them by rewriting and they are removed definitionally.
  rfl

/-- The morphisms of local systems of fibre homology induced by maps over the base compose: the
morphism induced by `f ≫ f'` is the composite of those induced by `f` and by `f'`. -/
@[reassoc (attr := simp)]
theorem serreFiberLocalSystemMapOver_comp_serreFiberLocalSystemMapOver {E'' : TopCat.{u}}
    {p'' : E'' ⟶ B} {f' : E' ⟶ E''} (hp'' : serreFibrations p'') (hf : f ≫ p' = p)
    (hf' : f' ≫ p'' = p') (q : ℕ) :
    serreFiberLocalSystemMapOver hp hp' M hf q ≫ serreFiberLocalSystemMapOver hp' hp'' M hf' q =
      serreFiberLocalSystemMapOver hp hp'' M (f := f ≫ f') (by rw [Category.assoc, hf', hf]) q := by
  ext b : 2
  rw [NatTrans.comp_app, serreFiberLocalSystemMapOver_app, serreFiberLocalSystemMapOver_app,
    serreFiberLocalSystemMapOver_app, ← TopCat.Hom.preimageMap_comp_preimageMap _ _ hf hf',
    Functor.map_comp]
  -- The `serreFiberLocalSystemObjIso` factors are identities, on fibres of the local systems that
  -- are those of the singular homology functor only up to unfolding, so `Category.id_comp` cannot
  -- remove them by rewriting and they are removed definitionally.
  rfl

/-- **A homology isomorphism on one fibre is one along its path component.** If `b` and `b'` are
joined by a path in the base, a map `f` over the base between Serre fibrations induces an
isomorphism on the homology of the fibres over `b` exactly when it does so over `b'`. -/
theorem isIso_singularHomologyMap_preimageMap_singleton_iff_of_joined (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) (q : ℕ) {b b' : B} (h : Joined b b') :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map (f.preimageMap hf {b})) ↔
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf {b'})) := by
  obtain ⟨γ⟩ := h
  have := NatTrans.isIso_app_iff_of_iso (serreFiberLocalSystemMapOver hp hp' M hf q)
    (asIso (FundamentalGroupoid.fromPath (.mk γ)))
  simpa only [serreFiberLocalSystemMapOver_app, isIso_comp_left_iff, isIso_comp_right_iff]
    using this

end TauCeti.TopCat

/-! ### Maps of Serre fibrations over the base, on a subspace -/

namespace TauCeti.TopCat

variable {E E' B : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}
  (C : Set B) (R : Type u) [Ring R] (hp : serreFibrations p) (hp' : serreFibrations p')

/-- **The morphism of local systems of fibre homology induced by a map over the base, on a
subspace.** A map `f : E ⟶ E'` with `f ≫ p' = p` between Serre fibrations over `B` maps the local
system `b ↦ Hq(p⁻¹(b); R)` restricted to `C ⊆ B` to the corresponding local system of `p'`, acting
on the fibre over each point of `C` by the map induced by the restriction of `f` to the fibres
(`TauCeti.TopCat.serreFiberLocalSystemOnMap_app`). It is the restriction to `C` of the morphism
`TauCeti.TopCat.serreFiberLocalSystemMapOver` of local systems on `B`. -/
def serreFiberLocalSystemOnMap (hf : f ≫ p' = p) (q : ℕ) :
    serreFiberLocalSystemOn C R hp q ⟶ serreFiberLocalSystemOn C R hp' q :=
  -- The universes are given explicitly: without them elaboration times out unifying the pullback
  -- along `𝟙 B` with the one along `ContinuousMap.id B` inside the restriction functor.
  (LocalCoefficientSystem.pullback.{u, u, u, u} (R := R) (X := TopCat.of C) (Y := B)
      ⟨Subtype.val, continuous_subtypeVal⟩).map
    (serreFiberLocalSystemMapOver hp hp' (ModuleCat.of R R) hf q)

/-- `TauCeti.TopCat.serreFiberLocalSystemOnMap` is the restriction to `C`, along
`ContinuousMap.subtypeVal C`, of the morphism `TauCeti.TopCat.serreFiberLocalSystemMapOver` of
local systems of fibre homology on `B` induced by `f`. -/
theorem serreFiberLocalSystemOnMap_def (hf : f ≫ p' = p) (q : ℕ) :
    serreFiberLocalSystemOnMap C R hp hp' hf q =
      (LocalCoefficientSystem.pullback.{u, u, u, u} (R := R) (X := TopCat.of C) (Y := B)
          (ContinuousMap.subtypeVal C)).map
        (serreFiberLocalSystemMapOver hp hp' (ModuleCat.of R R) hf q) :=
  (rfl)

/-- On the fibre over a point `b` of `C`, the morphism of local systems induced by a map `f` over
the base is the map induced on homology by the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f`. -/
@[simp]
theorem serreFiberLocalSystemOnMap_app (hf : f ≫ p' = p) (q : ℕ)
    (x : FundamentalGroupoid (TopCat.of C)) :
    (serreFiberLocalSystemOnMap C R hp hp' hf q).app x =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (.mk x.as.val)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
          (f.preimageMap hf {x.as.val}) ≫
        (serreFiberLocalSystemObjIso hp' (ModuleCat.of R R) q (.mk x.as.val)).inv := by
  rw [serreFiberLocalSystemOnMap, LocalCoefficientSystem.pullback_map_app,
    serreFiberLocalSystemMapOver_app]
  -- The image of `x` in the fundamental groupoid of `B` is the point `x.as.val` by definition.
  rfl

/-- When a map `f` over the base restricts to weak homotopy equivalences `p⁻¹(b) ⟶ p'⁻¹(b)` of the
fibres over all points `b` of `C`, the induced morphism of local systems of fibre homology on `C` is
an isomorphism. -/
theorem isIso_serreFiberLocalSystemOnMap (hf : f ≫ p' = p)
    (h : ∀ b ∈ C, (f.preimageMap hf {b}).hom.IsWeakHomotopyEquivalence) (q : ℕ) :
    IsIso (serreFiberLocalSystemOnMap C R hp hp' hf q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro x
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      (f.preimageMap hf {x.as.val})) :=
    (h x.as.val x.as.property).isIso_singularHomologyMap (ModuleCat.of R R) q
  rw [serreFiberLocalSystemOnMap_app]
  -- Both `serreFiberLocalSystemObjIso` factors are identities (`Iso.refl`), so the composite is the
  -- map on fibre homology up to unfolding; instance search does not see their `IsIso` instances
  -- through the restriction to `C`, so the isomorphism is closed definitionally.
  exact this

/-- The identity of `E` induces the identity morphism of local systems of fibre homology on `C`. -/
@[simp]
theorem serreFiberLocalSystemOnMap_id (q : ℕ) :
    serreFiberLocalSystemOnMap C R hp hp (f := 𝟙 E) (Category.id_comp p) q = 𝟙 _ := by
  rw [serreFiberLocalSystemOnMap, serreFiberLocalSystemMapOver_id, CategoryTheory.Functor.map_id]

/-- The morphisms of local systems of fibre homology induced by maps over the base compose: the
morphism induced by `f ≫ f'` is the composite of those induced by `f` and by `f'`. It is stated in
this direction so that `simp` can use it, as for `TopCat.Hom.preimageMap_comp_preimageMap`. -/
@[reassoc (attr := simp)]
theorem serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnMap {E'' : TopCat.{u}}
    {p'' : E'' ⟶ B} {f' : E' ⟶ E''} (hp'' : serreFibrations p'') (hf : f ≫ p' = p)
    (hf' : f' ≫ p'' = p') (q : ℕ) :
    serreFiberLocalSystemOnMap C R hp hp' hf q ≫ serreFiberLocalSystemOnMap C R hp' hp'' hf' q =
      serreFiberLocalSystemOnMap C R hp hp'' (f := f ≫ f') (by rw [Category.assoc, hf', hf]) q := by
  rw [serreFiberLocalSystemOnMap, serreFiberLocalSystemOnMap, serreFiberLocalSystemOnMap,
    ← Functor.map_comp, serreFiberLocalSystemMapOver_comp_serreFiberLocalSystemMapOver]

end TauCeti.TopCat

/-! ### Base change -/

namespace TauCeti.TopCat

variable {E B B' : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)

section

variable {R : Type w} [Ring R] (M : ModuleCat.{u} R) (g : B' ⟶ B) (q : ℕ)

/-- **The local system of fibre homology of a base change.** For a Serre fibration `p : E ⟶ B` and
a map `g : B' ⟶ B`, the local system `b' ↦ H_q((B' ×_B E)_{b'}; M)` of fibre homology of the base
change `B' ×_B E ⟶ B'` is the pullback along `g` of the local system `b ↦ H_q(p⁻¹(b); M)` of `p`:
the fibre of the base change over `b'` is the fibre of `p` over `g b'`. -/
def serreFiberLocalSystemPullbackFstIso :
    serreFiberLocalSystem (mem_serreFibrations_pullbackFst hp g) M q ≅
      (LocalCoefficientSystem.pullback g.hom).obj (serreFiberLocalSystem hp M q) :=
  haveI := CommSq.isIso_serreFiberLocalSystemMap
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq
    (mem_serreFibrations_pullbackFst hp g) hp M q
    (isWeakHomotopyEquivalence_fiberMap_pullbackSnd g p)
  asIso (CommSq.serreFiberLocalSystemMap
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq
    (mem_serreFibrations_pullbackFst hp g) hp M q)

/-- On the fibre over `b'`, the identification
`TauCeti.TopCat.serreFiberLocalSystemPullbackFstIso` is the map induced on homology by the
identification `TopCat.Hom.fiberPullbackFstIso` of the fibre of the base change over `b'` with the
fibre of `p` over `g b'`. -/
@[simp]
theorem serreFiberLocalSystemPullbackFstIso_hom_app (b' : FundamentalGroupoid B') :
    (serreFiberLocalSystemPullbackFstIso hp M g q).hom.app b' =
      (serreFiberLocalSystemObjIso (mem_serreFibrations_pullbackFst hp g) M q b').hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
          (p.fiberPullbackFstIso g b'.as).hom ≫
        (serreFiberLocalSystemObjIso hp M q (.mk (g b'.as))).inv := by
  rw [serreFiberLocalSystemPullbackFstIso, asIso_hom, CommSq.serreFiberLocalSystemMap_app,
    CommSq.fiberMap_pullbackSnd]

end

section

variable (R : Type u) [Ring R] (C : Set B') (g : B' ⟶ B) (q : ℕ)

/-- **The local system of fibre homology of a base change, on a subspace.** For a Serre fibration
`p : E ⟶ B`, a map `g : B' ⟶ B` and a subspace `C ⊆ B'`, the restriction to `C` of the local system
of fibre homology of the base change of `p` along `g` is the pullback along `C → B' → B` of the
local system of fibre homology of `p`. -/
def serreFiberLocalSystemOnPullbackFstIso :
    serreFiberLocalSystemOn C R (mem_serreFibrations_pullbackFst hp g) q ≅
      (LocalCoefficientSystem.pullback (X := TopCat.of C)
        (g.hom.comp ⟨Subtype.val, continuous_subtypeVal⟩)).obj
        (serreFiberLocalSystem hp (ModuleCat.of R R) q) :=
  (LocalCoefficientSystem.pullback (X := TopCat.of C) (Y := B')
      ⟨Subtype.val, continuous_subtypeVal⟩).mapIso
      (serreFiberLocalSystemPullbackFstIso hp (ModuleCat.of R R) g q) ≪≫
    ((LocalCoefficientSystem.pullbackCompIso (X := TopCat.of C) (Y := B')
      ⟨Subtype.val, continuous_subtypeVal⟩ g.hom).app
      (serreFiberLocalSystem hp (ModuleCat.of R R) q)).symm

/-- On the fibre over a point `b'` of `C`, the identification
`TauCeti.TopCat.serreFiberLocalSystemOnPullbackFstIso` is the map induced on homology by the
identification `TopCat.Hom.fiberPullbackFstIso` of the fibre of the base change over `b'` with the
fibre of `p` over `g b'`. -/
@[simp]
theorem serreFiberLocalSystemOnPullbackFstIso_hom_app (b' : FundamentalGroupoid (TopCat.of C)) :
    (serreFiberLocalSystemOnPullbackFstIso hp R C g q).hom.app b' =
      (serreFiberLocalSystemObjIso (mem_serreFibrations_pullbackFst hp g) (ModuleCat.of R R) q
          (.mk b'.as.val)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).map (p.fiberPullbackFstIso g b'.as.val).hom ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (.mk (g b'.as.val))).inv := by
  rw [serreFiberLocalSystemOnPullbackFstIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Iso.app_inv, LocalCoefficientSystem.pullbackCompIso_inv_app_app]
  -- The identity sits on the composite of the two pullback functors, which is the pullback along
  -- the composite only up to unfolding, so `Category.comp_id` is applied as a term.
  refine (Category.comp_id _).trans ?_
  rw [Functor.mapIso_hom, LocalCoefficientSystem.pullback_map_app,
    serreFiberLocalSystemPullbackFstIso_hom_app]
  -- The image of `b'` in the fundamental groupoid of `B'` is the point `b'.as.val` by definition.
  rfl

/-- **The local system of fibre homology of a base change is natural in maps over the base.** For
a map `f` over `B` between Serre fibrations `p` and `p'`, the identifications
`TauCeti.TopCat.serreFiberLocalSystemOnPullbackFstIso` of the local systems of fibre homology of the
base changes along `g`, restricted to `C ⊆ B'`, carry the morphism induced by the base change of
`f` to the pullback of the morphism `TauCeti.TopCat.serreFiberLocalSystemMapOver` induced by `f`. -/
@[reassoc]
theorem serreFiberLocalSystemOnMap_comp_serreFiberLocalSystemOnPullbackFstIso_hom
    {E' : TopCat.{u}} {p' : E' ⟶ B} {f : E ⟶ E'} (hp' : serreFibrations p') (hf : f ≫ p' = p) :
    serreFiberLocalSystemOnMap C R (mem_serreFibrations_pullbackFst hp g)
        (mem_serreFibrations_pullbackFst hp' g)
        (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) q ≫
        (serreFiberLocalSystemOnPullbackFstIso hp' R C g q).hom =
      (serreFiberLocalSystemOnPullbackFstIso hp R C g q).hom ≫
        (LocalCoefficientSystem.pullback (X := TopCat.of C)
          (g.hom.comp ⟨Subtype.val, continuous_subtypeVal⟩)).map
          (serreFiberLocalSystemMapOver hp hp' (ModuleCat.of R R) hf q) := by
  ext x : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, serreFiberLocalSystemOnMap_app,
    serreFiberLocalSystemOnPullbackFstIso_hom_app, serreFiberLocalSystemOnPullbackFstIso_hom_app,
    LocalCoefficientSystem.pullback_map_app, serreFiberLocalSystemMapOver_app]
  -- The `serreFiberLocalSystemObjIso` factors are identities, so both sides are the maps induced
  -- on homology by the two sides of the naturality square of `TopCat.Hom.fiberPullbackFstIso`.
  change ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map _ ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map _ =
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map _ ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map _
  exact (Functor.map_comp _ _ _).symm.trans <| (congrArg _
    (TopCat.Hom.preimageMap_pullbackMapOfCompEq_comp_fiberPullbackFstIso_hom g hf x.as.val)).trans
      (Functor.map_comp _ _ _)

end

end TauCeti.TopCat

/-! ### Base change to a contractible space -/

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}

variable (hp : serreFibrations p) (hp' : serreFibrations p') {R : Type w} [Ring R]
  (M : ModuleCat.{u} R) (q : ℕ)
include hp hp'

/-- **Base change along a contractible space sees the fibre.** For a map `f` of Serre fibrations
over `B` and a map `g : C ⟶ B` from a contractible space, `f` induces an isomorphism on the homology
of the base changes along `g` exactly when it induces one on the homology of the fibres over `g c`.
-/
theorem isIso_singularHomologyMap_pullbackMapOfCompEq_iff (hf : f ≫ p' = p)
    {C : _root_.TopCat.{u}} [ContractibleSpace C] (g : C ⟶ B) (c : C) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (_root_.TopCat.pullbackMapOfCompEq g hf)) ↔
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf {g c})) := by
  let H := (singularHomologyFunctor (ModuleCat.{u} R) q).obj M
  have h₁ : IsIso (H.map (p.pullbackFiberι g (rfl : g c = g c))) :=
    isIso_singularHomologyMap_pullbackFiberι hp M q g rfl
  have h₂ : IsIso (H.map (p'.pullbackFiberι g (rfl : g c = g c))) :=
    isIso_singularHomologyMap_pullbackFiberι hp' M q g rfl
  have hcomm : p.pullbackFiberι g (rfl : g c = g c) ≫ _root_.TopCat.pullbackMapOfCompEq g hf =
      f.preimageMap hf {g c} ≫ p'.pullbackFiberι g rfl := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      _root_.TopCat.coe_pullbackMapOfCompEq_apply, TopCat.Hom.coe_pullbackFiberι_apply,
      TopCat.Hom.coe_pullbackFiberι_apply, TopCat.Hom.coe_preimageMap_apply]
  have hH := congrArg H.map hcomm
  rw [H.map_comp, H.map_comp] at hH
  exact ⟨fun _ ↦ IsIso.of_isIso_fac_right hH.symm, fun _ ↦ IsIso.of_isIso_fac_left hH⟩

/-- **A homology isomorphism over a subset contractible in the base is one on fibres.** Let `f` be a
map of Serre fibrations over `B`, and `S ⊆ B` a nonempty subset whose inclusion factors as `j ≫ g`
through a contractible space `C`. If `f` induces an isomorphism on the homology of the parts over
`S`, it induces one on the homology of the fibres over every point `g c`. -/
theorem isIso_singularHomologyMap_preimageMap_singleton_of_comp_eq (hf : f ≫ p' = p) {S : Set B}
    {C : _root_.TopCat.{u}} [ContractibleSpace C] (g : C ⟶ B) (j : _root_.TopCat.of S ⟶ C)
    (hj : j ≫ g = _root_.TopCat.ofHom (ContinuousMap.subtypeVal S)) (hS : S.Nonempty)
    (h : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf S))) (c : C) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj M).map
      (f.preimageMap hf {g c})) := by
  let H := (singularHomologyFunctor (ModuleCat.{u} R) q).obj M
  obtain ⟨b, hb⟩ := hS
  have hjb (s : S) : g (j s) = s := ConcreteCategory.congr_hom hj s
  -- By the previous theorem the points of `C` are interchangeable, so take the one under `b ∈ S`.
  rw [← isIso_singularHomologyMap_pullbackMapOfCompEq_iff hp hp' M q hf g c,
    isIso_singularHomologyMap_pullbackMapOfCompEq_iff hp hp' M q hf g (j ⟨b, hb⟩), hjb ⟨b, hb⟩]
  -- The part of a space over `S` maps to the base change along `g`, by `x ↦ (j (r x), x)`.
  let l {X : _root_.TopCat.{u}} (r : X ⟶ B) : _root_.TopCat.of (r ⁻¹' S) ⟶
      _root_.TopCat.of {x : C × X // g x.1 = r x.2} :=
    _root_.TopCat.ofHom ⟨fun x ↦ ⟨(j ⟨r x, x.property⟩, x), hjb _⟩, by fun_prop⟩
  have hl_coe {X : _root_.TopCat.{u}} (r : X ⟶ B) (x : r ⁻¹' S) :
      (l r x : C × X) = (j ⟨r x, x.property⟩, x.val) := rfl
  have hi_coe {X : _root_.TopCat.{u}} (r : X ⟶ B) (x : r.fiber b) :
      (r.hom.preimageInclusion hb x : X) = x.val := r.hom.coe_preimageInclusion_apply hb x
  -- The composite of the inclusion of the fibre with this map is the inclusion of the fibre in the
  -- base change, a homology isomorphism.
  have hil {X : _root_.TopCat.{u}} (r : X ⟶ B) (hr : serreFibrations r) :
      IsIso (H.map (r.hom.preimageInclusion hb) ≫ H.map (l r)) := by
    have : r.hom.preimageInclusion hb ≫ l r = r.pullbackFiberι g (hjb ⟨b, hb⟩) := by
      refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      have hx : r x.val = b := x.property
      rw [ConcreteCategory.comp_apply, hl_coe, TopCat.Hom.coe_pullbackFiberι_apply]
      simp only [hi_coe, hx]
    rw [← H.map_comp, this]
    exact isIso_singularHomologyMap_pullbackFiberι hr M q g _
  have hl : l p ≫ _root_.TopCat.pullbackMapOfCompEq g hf = f.preimageMap hf S ≫ l p' := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    have hx : p' (f x.val) = p x.val := ConcreteCategory.congr_hom hf x.val
    have hy : (f.preimageMap hf S x : E') = f x.val := TopCat.Hom.coe_preimageMap_apply ..
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      _root_.TopCat.coe_pullbackMapOfCompEq_apply, hl_coe, hl_coe]
    simp only [hy, hx]
  -- So on homology the map of fibres is a retract of the map of the parts over `S`.
  have := hil p hp
  have := hil p' hp'
  exact (MorphismProperty.isomorphisms _).of_ladder_isIso_comp
    ((CommSq.mk (f.preimageInclusion_comp_preimageMap hf hb)).map H).w
    ((CommSq.mk hl).map H).w h

end TauCeti.TopCat
