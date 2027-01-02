/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalSystem
public import TauCeti.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.TopCat.Path

/-!
# The local system of fibre cohomology of a Serre fibration

Let `p : E → B` be a Serre fibration (`TauCeti.TopCat.serreFibrations`). For a path `γ` from `b₀`
to `b₁` in `B`, the base change `γ*E = {(t, e) | γ t = p e}` of `p` along `γ` is a Serre fibration
over the interval, and the inclusions of the fibres over `b₀` and `b₁` into `γ*E` are weak homotopy
equivalences. They induce isomorphisms on singular cohomology, and the **transport** along `γ`
(`TauCeti.TopCat.fiberCohomologyTransport`) is the composite

`Hⁿ(p⁻¹(b₀); M) ≅ Hⁿ(γ*E; M) ≅ Hⁿ(p⁻¹(b₁); M)`

of the inverse of the restriction to the fibre over `b₀` with the restriction to the fibre over
`b₁`. It depends only on the homotopy class of `γ` relative to its end points, sends constant paths
to identities and concatenations to composites, so `b ↦ Hⁿ(p⁻¹(b); M)` is a local coefficient
system on `B` (`TauCeti.TopCat.serreFiberCohomologyLocalSystem`), the local system of fibre
cohomology of `p`. With path transport as its monodromy, it is the coefficient system of the second
page `E₂^{s,t} = H^s(B; H^t(F; M))` of the cohomological Serre spectral sequence of `p`. This is the
cohomological counterpart of the local system of fibre homology
`TauCeti.TopCat.serreFiberLocalSystem`, with the same construction: the fibre inclusions are now
inverted on the source side of the transport rather than on its target side.

As for homology, everything is a special case of transport over an arbitrary contractible parameter
space `K` (`TauCeti.TopCat.pullbackFiberCohomologyTransport`): for a map `g : K → B` and points
`t₀, t₁` of `K`, the inclusions of the fibres over `g t₀` and `g t₁` into the base change of `p`
along `g` induce isomorphisms on cohomology, which compose to a map between the cohomology of the
two fibres. This transport is transitive, natural in maps of parameter spaces over `B` and in maps
of fibrations, and trivial along paths in `K` on which `g` is constant. Homotopy invariance follows
by taking for `K` the square, on which a homotopy of paths is defined.

A map of Serre fibrations, that is, a commutative square from `p` to `p'` over `g : B → B'`, maps
the pullback along `g` of the local system of fibre cohomology of `p'` to that of `p`, acting on the
fibres by restriction along the maps of fibres
(`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap`); this is contravariant, where the
corresponding map of fibre homology is covariant. It is an isomorphism when the maps of fibres are
weak homotopy equivalences, as for the base change of a Serre fibration. For a map over the identity
of `B`, it is a morphism of local systems on `B`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystemMapOver`), which is functorial and compatible with
base change (`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso_hom_naturality`). A
linear map of value modules `M ⟶ M'`, acting on cochains by postcomposition, likewise maps the local
system of fibre cohomology with values in `M` to that with values in `M'`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystemMapCoeff`).

When `p` has a lifting function `Λ`, so that it is a Hurewicz fibration with a transport map
`Λ.transport γ` between its fibres, the transport on cohomology along `γ` is inverse to the
restriction along `Λ.transport γ`
(`TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport` and
`TauCeti.TopCat.singularCohomologyMap_fiberTransport_comp_fiberCohomologyTransport`).

## Main definitions

* `TauCeti.TopCat.pullbackFiberCohomologyTransport`: transport on cohomology over a contractible
  parameter space.
* `TauCeti.TopCat.fiberCohomologyTransport`: transport on cohomology along a path.
* `TauCeti.TopCat.serreFiberCohomologyLocalSystem`: the local system `b ↦ Hⁿ(p⁻¹(b); M)`.
* `CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap`: the morphism of local systems induced
  by a map of Serre fibrations.
* `TauCeti.TopCat.serreFiberCohomologyLocalSystemMapOver`: the morphism of local systems on `B`
  induced by a map of Serre fibrations over `B`.
* `TauCeti.TopCat.serreFiberCohomologyLocalSystemMapCoeff`: the morphism of local systems induced
  by a map of value modules.
* `TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`: the local system of fibre
  cohomology of a base change of `p` along `g` is the pullback along `g` of that of `p`.
* `TauCeti.TopCat.serreFiberCohomologyLocalSystemOn`: its restriction to a subspace of `B`.
* `CategoryTheory.CommSq.serreFiberCohomologyLocalSystemOnMap`: the morphism of these restrictions
  induced by a map of Serre fibrations, on subspaces of the bases.

## Main results

* `TauCeti.TopCat.fiberCohomologyTransport_congr`, `TauCeti.TopCat.fiberCohomologyTransport_refl`,
  `TauCeti.TopCat.fiberCohomologyTransport_trans`: transport is invariant under homotopy and
  functorial.
* `TauCeti.TopCat.fiberCohomologyTransport_symm_comp`,
  `TauCeti.TopCat.fiberCohomologyTransport_comp_symm`: transport along the reverse of a path is
  inverse to transport along it.
* `TauCeti.TopCat.singularCohomologyMap_inclusion_comp_fiberCohomologyTransport`: the restrictions
  to the fibres of a class over a subset `S` of `B` are carried to one another by transport along
  every path in `S`.
* `TauCeti.TopCat.fiberCohomologyTransport_naturality`: transport is natural in maps of Serre
  fibrations.
* `TauCeti.TopCat.fiberCohomologyTransport_naturality_coeff`: transport is natural in the value
  module.
* `TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport`,
  `TauCeti.TopCat.singularCohomologyMap_fiberTransport_comp_fiberCohomologyTransport`: for a
  fibration with a lifting function, transport on cohomology is inverse to the restriction along
  the transport map.
* `CategoryTheory.CommSq.isIso_serreFiberCohomologyLocalSystemMap`: a map of Serre fibrations which
  is a weak homotopy equivalence on every fibre induces an isomorphism of local systems of fibre
  cohomology.
* `TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso_hom_naturality`: the local system
  of fibre cohomology of a base change is natural in maps over the base.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence, with local coefficients).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.2.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology unitInterval

universe w w' u

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-! ### Fibre inclusions into a base change -/

section Pullback

variable {K : TopCat.{u}}

variable (hp : serreFibrations p)
include hp

variable {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (n : ℕ)

/-- Over a contractible base, the fibre inclusions into a base change of a Serre fibration induce
isomorphisms on singular cohomology, for any chain coefficients and values in any module. -/
theorem isIso_singularCohomologyMap_pullbackFiberι [ContractibleSpace K]
    (g : K ⟶ B) {t : K} {b : B} (h : g t = b) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (p.pullbackFiberι g h) n) :=
  (isWeakHomotopyEquivalence_pullbackFiberι hp g h).isIso_singularCohomologyMap R k M n

/-- **Transport on cohomology over a contractible parameter space.** For a Serre fibration `p`, a
map `g : K ⟶ B` from a contractible space and points `t₀, t₁` of `K` over `b₀, b₁`, the map
`Hⁿ(p⁻¹(b₀); M) → Hⁿ(p⁻¹(b₁); M)` given by the inverse of the restriction to the fibre over `b₀`
from the base change of `p` along `g`, at `t₀`, followed by the restriction to the fibre over `b₁`,
at `t₁`. -/
def pullbackFiberCohomologyTransport [ContractibleSpace K] (g : K ⟶ B)
    {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n :=
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  inv (_root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n) ≫
    _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₁) n

variable [ContractibleSpace K]

/-- The restriction to the fibre at the starting point, followed by transport, is the restriction
to the fibre at the end point. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport (g : K ⟶ B)
    {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n ≫
        pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ =
      _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₁) n := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  simp [pullbackFiberCohomologyTransport]

/-- **Characterization of transport.** Transport is the unique map which, preceded by the
restriction to the fibre at the starting point, is the restriction to the fibre at the end point. -/
theorem eq_pullbackFiberCohomologyTransport_iff (g : K ⟶ B) {t₀ t₁ : K}
    {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁)
    (f : (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n) :
    f = pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ ↔
      _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n ≫ f =
        _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₁) n := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n),
    singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport]

/-- Transport from a point to itself is the identity. -/
@[simp]
theorem pullbackFiberCohomologyTransport_self (g : K ⟶ B) {t : K} {b : B} (h : g t = b) :
    pullbackFiberCohomologyTransport hp R k M n g h h = 𝟙 _ :=
  ((eq_pullbackFiberCohomologyTransport_iff hp R k M n g h h _).2 (Category.comp_id _)).symm

/-- **Transport is transitive.** -/
@[reassoc (attr := simp)]
theorem pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport (g : K ⟶ B)
    {t₀ t₁ t₂ : K} {b₀ b₁ b₂ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) (h₂ : g t₂ = b₂) :
    pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ ≫
        pullbackFiberCohomologyTransport hp R k M n g h₁ h₂ =
      pullbackFiberCohomologyTransport hp R k M n g h₀ h₂ :=
  (eq_pullbackFiberCohomologyTransport_iff hp R k M n g h₀ h₂ _).2 (by simp)

/-- **Transport along a path on which the map to `B` is constant is the identity.** If `γ` is a path
from `t₀` to `t₁` in `K` which `g` maps to the point `b`, then transport from `t₀` to `t₁` is the
identity of the cohomology of the fibre over `b`: the fibre inclusions at `t₀` and `t₁` are
homotopic through the fibre inclusions at the points of `γ`. -/
theorem pullbackFiberCohomologyTransport_eq_id (g : K ⟶ B) {t₀ t₁ : K} {b : B}
    (γ : Path t₀ t₁) (hγ : ∀ s, g (γ s) = b) (h₀ : g t₀ = b) (h₁ : g t₁ = b) :
    pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ = 𝟙 _ := by
  refine ((eq_pullbackFiberCohomologyTransport_iff hp R k M n g h₀ h₁ _).2 ?_).symm
  rw [Category.comp_id]
  exact (p.pullbackFiberιHomotopy g γ hγ h₀ h₁).congr_singularCohomologyMap R k M n

/-- **Transport is natural in maps of Serre fibrations.** For a commutative square from `p` to `p'`
over `g_B : B ⟶ B'`, and a map `φ : K ⟶ K'` of contractible parameter spaces compatible with
`g : K ⟶ B` and `g' : K' ⟶ B'`, transport along `g'` followed by the restriction along the map of
fibres over `b₁` is the restriction along the map of fibres over `b₀` followed by transport along
`g`. -/
@[reassoc]
theorem pullbackFiberCohomologyTransport_naturality {E' B' K' : TopCat.{u}} {p' : E' ⟶ B'}
    [ContractibleSpace K'] {f : E ⟶ E'} {g_B : B ⟶ B'} (sq : CommSq f p p' g_B)
    (hp' : serreFibrations p') (g : K ⟶ B) (g' : K' ⟶ B') (φ : K ⟶ K')
    (hφ : φ ≫ g' = g ≫ g_B) {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁)
    (h₀' : g' (φ t₀) = g_B b₀) (h₁' : g' (φ t₁) = g_B b₁) :
    pullbackFiberCohomologyTransport hp' R k M n g' h₀' h₁' ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b₁) n =
      _root_.TopCat.singularCohomologyMap (sq.fiberMap b₀) n ≫
        pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp' R k M n g' h₀'
  -- On a fibre, restriction from the base change of `p'` along the map of fibres is restriction
  -- along the map of base changes, followed by restriction to the fibre of the base change of `p`.
  have hm {t : K} {b : B} (h : g t = b) (h' : g' (φ t) = g_B b) :
      _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
          (p'.pullbackFiberι g' h') n ≫ _root_.TopCat.singularCohomologyMap (sq.fiberMap b) n =
        _root_.TopCat.singularCohomologyMap (sq.pullbackMapOfCompEq φ hφ) n ≫
          _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h) n := by
    rw [← _root_.TopCat.singularCohomologyMap_comp, ← _root_.TopCat.singularCohomologyMap_comp,
      sq.pullbackFiberι_comp_pullbackMapOfCompEq]
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap (p'.pullbackFiberι g' h₀') n)]
  simp only [singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport_assoc,
    hm h₁ h₁', reassoc_of% (hm h₀ h₀'),
    singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport]

/-- **Transport is natural in maps of parameter spaces.** If `φ : K' ⟶ K` lies over `B`, that is
`φ ≫ g = g'`, transport along `g'` from `t₀` to `t₁` is transport along `g` from `φ t₀` to
`φ t₁`, here written `t₀'` and `t₁'`. -/
theorem pullbackFiberCohomologyTransport_comp_left {K' : TopCat.{u}} [ContractibleSpace K']
    (g : K ⟶ B) (g' : K' ⟶ B) (φ : K' ⟶ K) (hφ : φ ≫ g = g')
    {t₀ t₁ : K'} {t₀' t₁' : K} (ht₀ : φ t₀ = t₀') (ht₁ : φ t₁ = t₁') {b₀ b₁ : B}
    (h₀ : g' t₀ = b₀) (h₁ : g' t₁ = b₁) (h₀' : g t₀' = b₀) (h₁' : g t₁' = b₁) :
    pullbackFiberCohomologyTransport hp R k M n g' h₀ h₁ =
      pullbackFiberCohomologyTransport hp R k M n g h₀' h₁' := by
  subst hφ ht₀ ht₁
  -- This is naturality for the identity map of `p`.
  simpa using (pullbackFiberCohomologyTransport_naturality hp R k M n
    (CommSq.mk (by simp : 𝟙 E ≫ p = p ≫ 𝟙 B)) hp (φ ≫ g) g φ (Category.comp_id _).symm
    h₀ h₁ h₀' h₁').symm

instance isIso_pullbackFiberCohomologyTransport (g : K ⟶ B) {t₀ t₁ : K} {b₀ b₁ : B}
    (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    IsIso (pullbackFiberCohomologyTransport hp R k M n g h₀ h₁) := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₁
  unfold pullbackFiberCohomologyTransport
  infer_instance

/-- **Transport is natural in the value module.** Transport commutes with the maps induced on
cohomology by a linear map `ψ : M ⟶ M'` of value modules, which postcompose cochains with `ψ`. -/
@[reassoc]
theorem pullbackFiberCohomologyTransport_naturality_coeff {M' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (g : K ⟶ B) {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ ≫
        HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₁)).chainComplex R).linearYonedaObjMap k ψ) n =
      HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₀)).chainComplex R).linearYonedaObjMap k ψ) n ≫
        pullbackFiberCohomologyTransport hp R k M' n g h₀ h₁ := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  -- Restriction along any map commutes with the coefficient map: on cochains, the first is
  -- precomposition and the second is postcomposition.
  have hψ {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) :
      _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n ≫
          HomologicalComplex.homologyMap
            (((_root_.TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k ψ) n =
        HomologicalComplex.homologyMap
            (((_root_.TopCat.toSSet.obj Y).chainComplex R).linearYonedaObjMap k ψ) n ≫
          _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M') f n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · n)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k _ ψ).symm
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n)]
  simp only [singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport_assoc,
    hψ, reassoc_of% hψ, singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport]

end Pullback

/-! ### Transport along paths -/

section Path

variable {b₀ b₁ b₂ : B}

variable (hp : serreFibrations p) {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w')
  [Ring k] [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (n : ℕ)
include hp

/-- **Transport on fibre cohomology along a path.** For a Serre fibration `p` and a path `γ` from
`b₀` to `b₁`, the inverse of the isomorphism `Hⁿ(γ*E; M) ≅ Hⁿ(p⁻¹(b₀); M)` induced by the
inclusion of the fibre over `b₀` into the base change `γ*E` of `p` along `γ`, followed by the
isomorphism `Hⁿ(γ*E; M) ≅ Hⁿ(p⁻¹(b₁); M)` induced by the inclusion of the fibre over `b₁`. -/
def fiberCohomologyTransport (γ : Path b₀ b₁) :
    (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n :=
  pullbackFiberCohomologyTransport hp R k M n (TopCat.pathEquiv.symm γ).hom (t₀ := 0) (t₁ := 1)
    (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁

/-- Transport along a path is transport over the interval, along the path seen as a map from
`TopCat.I`, from `0` to `1`. -/
lemma fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ =
      pullbackFiberCohomologyTransport hp R k M n (TopCat.pathEquiv.symm γ).hom (t₀ := 0)
        (t₁ := 1) (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁ :=
  (rfl)

/-- **Characterization of transport along a path.** The restriction from `γ*E` to the fibre over
`b₀`, followed by transport along `γ`, is the restriction to the fibre over `b₁`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_pullbackFiberι_comp_fiberCohomologyTransport (γ : Path b₀ b₁) :
    _root_.TopCat.singularCohomologyMap
        (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0) (TopCat.pathEquiv.symm γ).hom₀)
        n ≫ fiberCohomologyTransport hp R k M n γ =
      _root_.TopCat.singularCohomologyMap
        (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1) (TopCat.pathEquiv.symm γ).hom₁)
        n :=
  singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport hp R k M n _ _ _

/-- Transport along `γ` is the unique map which, preceded by the restriction from `γ*E` to the
fibre over `b₀`, is the restriction to the fibre over `b₁`. -/
theorem eq_fiberCohomologyTransport_iff (γ : Path b₀ b₁)
    (f : (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n) :
    f = fiberCohomologyTransport hp R k M n γ ↔
      _root_.TopCat.singularCohomologyMap
          (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0) (TopCat.pathEquiv.symm γ).hom₀)
          n ≫ f =
        _root_.TopCat.singularCohomologyMap
          (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1) (TopCat.pathEquiv.symm γ).hom₁)
          n :=
  eq_pullbackFiberCohomologyTransport_iff hp R k M n _ _ _ f

instance isIso_fiberCohomologyTransport (γ : Path b₀ b₁) :
    IsIso (fiberCohomologyTransport hp R k M n γ) := by
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  infer_instance

/-- **Transport along the image of a path in a contractible space.** For `g : K ⟶ B` with `K`
contractible and a path `ε` from `t₀` to `t₁` in `K`, transport along the image of `ε` under `g` is
transport over `K` from `t₀` to `t₁`. -/
theorem fiberCohomologyTransport_map_eq_pullbackFiberCohomologyTransport {K : TopCat.{u}}
    [ContractibleSpace K] (g : K ⟶ B) {t₀ t₁ : K} (ε : Path t₀ t₁) :
    fiberCohomologyTransport hp R k M n (ε.map g.hom.continuous) =
      pullbackFiberCohomologyTransport hp R k M n g (rfl : g t₀ = g t₀) (rfl : g t₁ = g t₁) := by
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  exact pullbackFiberCohomologyTransport_comp_left hp R k M n g _ (TopCat.pathEquiv.symm ε).hom
    (TopCat.pathEquiv_symm_map_hom ε g).symm (TopCat.pathEquiv.symm ε).hom₀
    (TopCat.pathEquiv.symm ε).hom₁ _ _ _ _

/-- **Transport along a path is natural in the value module.** -/
@[reassoc]
theorem fiberCohomologyTransport_naturality_coeff {M' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ ≫
        HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₁)).chainComplex R).linearYonedaObjMap k ψ) n =
      HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₀)).chainComplex R).linearYonedaObjMap k ψ) n ≫
        fiberCohomologyTransport hp R k M' n γ :=
  pullbackFiberCohomologyTransport_naturality_coeff hp R k M n ψ _ _ _

/-- **Transport along a constant path is the identity.** -/
@[simp]
theorem fiberCohomologyTransport_refl (b : B) :
    fiberCohomologyTransport hp R k M n (Path.refl b) = 𝟙 _ := by
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  exact pullbackFiberCohomologyTransport_eq_id hp R k M n
    (TopCat.pathEquiv.symm (Path.refl b)).hom (b := b)
    (TopCat.pathEquiv ⟨𝟙 _, rfl, rfl⟩)
    (fun _ ↦ by rw [TopCat.pathEquiv_symm_hom_apply, Path.refl_apply]) (by simp) (by simp)

/-- **Transport is invariant under homotopy of paths** relative to their end points. -/
theorem fiberCohomologyTransport_congr {γ γ' : Path b₀ b₁} (h : γ.Homotopic γ') :
    fiberCohomologyTransport hp R k M n γ = fiberCohomologyTransport hp R k M n γ' := by
  obtain ⟨F⟩ := h
  -- Transport over the square on which `F` is defined: transport along `γ` and `γ'` is transport
  -- along its left and right edges, and transport along its bottom and top edges, on which `F` is
  -- constant, is the identity.
  have hl : fiberCohomologyTransport hp R k M n γ =
      pullbackFiberCohomologyTransport hp R k M n F.squareHom (F.squareHom_apply_source 0)
        (F.squareHom_apply_target 0) :=
    pullbackFiberCohomologyTransport_comp_left hp R k M n F.squareHom _ (TopCat.squareVertical 0)
      (by simp) (TopCat.squareVertical_apply_zero 0) (TopCat.squareVertical_apply_one 0) _ _ _ _
  have hr : fiberCohomologyTransport hp R k M n γ' =
      pullbackFiberCohomologyTransport hp R k M n F.squareHom (F.squareHom_apply_source 1)
        (F.squareHom_apply_target 1) :=
    pullbackFiberCohomologyTransport_comp_left hp R k M n F.squareHom _ (TopCat.squareVertical 1)
      (by simp) (TopCat.squareVertical_apply_zero 1) (TopCat.squareVertical_apply_one 1) _ _ _ _
  have hb := pullbackFiberCohomologyTransport_eq_id hp R k M n F.squareHom
    (TopCat.squareHorizontal 0) (fun s ↦ by simpa using F.squareHom_apply_source s)
    (F.squareHom_apply_source 0) (F.squareHom_apply_source 1)
  have ht := pullbackFiberCohomologyTransport_eq_id hp R k M n F.squareHom
    (TopCat.squareHorizontal 1) (fun s ↦ by simpa using F.squareHom_apply_target s)
    (F.squareHom_apply_target 0) (F.squareHom_apply_target 1)
  rw [hl, hr, ← Category.comp_id
      (pullbackFiberCohomologyTransport hp R k M n F.squareHom _ (F.squareHom_apply_target 0)),
    ← ht, pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport,
    ← pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport hp R k M n
      F.squareHom _ (F.squareHom_apply_source 1), hb, Category.id_comp]

/-- **Transport along a concatenation is the composite of the transports.** -/
@[simp]
theorem fiberCohomologyTransport_trans (γ : Path b₀ b₁) (δ : Path b₁ b₂) :
    fiberCohomologyTransport hp R k M n (γ.trans δ) =
      fiberCohomologyTransport hp R k M n γ ≫ fiberCohomologyTransport hp R k M n δ := by
  -- Transport over the interval along `γ.trans δ` passes through the midpoint, and its two halves
  -- are transport along `γ` and along `δ`.
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport,
    fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport,
    fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport,
    ← pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport hp R k M n _ _
      (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ),
    pullbackFiberCohomologyTransport_comp_left hp R k M n _ _ TopCat.I.firstHalf
      (TopCat.firstHalf_comp_pathEquiv_symm_trans_hom γ δ)
      TopCat.I.firstHalf_zero TopCat.I.firstHalf_one (TopCat.pathEquiv.symm γ).hom₀
      (TopCat.pathEquiv.symm γ).hom₁
      (TopCat.pathEquiv.symm (γ.trans δ)).hom₀ (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ),
    pullbackFiberCohomologyTransport_comp_left hp R k M n _ _ TopCat.I.secondHalf
      (TopCat.secondHalf_comp_pathEquiv_symm_trans_hom γ δ)
      TopCat.I.secondHalf_zero TopCat.I.secondHalf_one (TopCat.pathEquiv.symm δ).hom₀
      (TopCat.pathEquiv.symm δ).hom₁
      (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ) (TopCat.pathEquiv.symm (γ.trans δ)).hom₁]

/-- Transport back along the reverse of a path, followed by transport along the path, is the
identity. -/
@[reassoc (attr := simp)]
theorem fiberCohomologyTransport_symm_comp (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ.symm ≫ fiberCohomologyTransport hp R k M n γ = 𝟙 _ := by
  rw [← fiberCohomologyTransport_trans,
    ← fiberCohomologyTransport_congr hp R k M n ⟨Path.Homotopy.reflSymmTrans γ⟩,
    fiberCohomologyTransport_refl]

/-- Transport along a path, followed by transport back along its reverse, is the identity. -/
@[reassoc (attr := simp)]
theorem fiberCohomologyTransport_comp_symm (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ ≫ fiberCohomologyTransport hp R k M n γ.symm = 𝟙 _ := by
  simpa using fiberCohomologyTransport_symm_comp hp R k M n γ.symm

/-- **Transport along a path is natural in maps of Serre fibrations.** For a commutative square
from `p` to `p'` over `g : B ⟶ B'`, transport along the image of `γ` under `g` followed by the
restriction along the map of fibres over `b₁` is the restriction along the map of fibres over `b₀`
followed by transport along `γ`. -/
@[reassoc]
theorem fiberCohomologyTransport_naturality {E' B' : TopCat.{u}} {p' : E' ⟶ B'} {f : E ⟶ E'}
    {g : B ⟶ B'} (sq : CommSq f p p' g) (hp' : serreFibrations p') (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp' R k M n (γ.map g.hom.continuous) ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b₁) n =
      _root_.TopCat.singularCohomologyMap (sq.fiberMap b₀) n ≫
        fiberCohomologyTransport hp R k M n γ :=
  pullbackFiberCohomologyTransport_naturality hp R k M n sq hp' (TopCat.pathEquiv.symm γ).hom
    (TopCat.pathEquiv.symm (γ.map g.hom.continuous)).hom (𝟙 _)
    (by rw [Category.id_comp, TopCat.pathEquiv_symm_map_hom])
    (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁ (by simp) (by simp)

/-- **The local system of fibre cohomology of a Serre fibration** `b ↦ Hⁿ(p⁻¹(b); M)`, with
singular cohomology with chain coefficients `R` and values in a module `M`. The class of a path
acts by transport along it (`TauCeti.TopCat.fiberCohomologyTransport`). -/
def serreFiberCohomologyLocalSystem : LocalCoefficientSystem.{w', u, u} k B where
  obj b := (p.fiber b.as).singularCohomology R k M n
  map {b₀ b₁} := Quotient.lift (fun γ ↦ fiberCohomologyTransport hp R k M n γ)
    (fun _ _ h ↦ fiberCohomologyTransport_congr hp R k M n h)
  -- The identity of the fundamental groupoid is the class of the constant path
  -- (`FundamentalGroupoid.id_eq_path_refl`).
  map_id b := fiberCohomologyTransport_refl hp R k M n b.as
  -- Composition in the fundamental groupoid is the class of the concatenation
  -- (`FundamentalGroupoid.comp_eq`), on which `Quotient.lift` evaluates by definition.
  map_comp f g := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    induction g using Path.Homotopic.Quotient.ind with | mk δ =>
    exact fiberCohomologyTransport_trans hp R k M n γ δ

/-- The value of the local system of fibre cohomology at a point is the cohomology of the fibre
over it. -/
def serreFiberCohomologyLocalSystemObjIso (b : FundamentalGroupoid B) :
    (serreFiberCohomologyLocalSystem hp R k M n).obj b ≅
      (p.fiber b.as).singularCohomology R k M n :=
  Iso.refl _

/-- The local system of fibre cohomology sends the class of a path to transport along it. -/
@[simp]
theorem serreFiberCohomologyLocalSystem_map_mk {b₀ b₁ : FundamentalGroupoid B}
    (γ : Path b₀.as b₁.as) :
    (serreFiberCohomologyLocalSystem hp R k M n).map (Path.Homotopic.Quotient.mk γ) =
      (serreFiberCohomologyLocalSystemObjIso hp R k M n b₀).hom ≫
        fiberCohomologyTransport hp R k M n γ ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M n b₁).inv := by
  simp only [serreFiberCohomologyLocalSystemObjIso, Iso.refl_hom, Iso.refl_inv]
  -- `Quotient.lift` evaluates on the class of a path by definition.
  rfl

/-- **Functoriality of the local system of fibre cohomology in the value module.** A linear map
`ψ : M ⟶ M'` of value modules induces a morphism of local systems of fibre cohomology, acting on
the fibre over each point by the map induced on cohomology by `ψ`. -/
def serreFiberCohomologyLocalSystemMapCoeff {M' : ModuleCat.{u} A} (ψ : M ⟶ M') :
    serreFiberCohomologyLocalSystem hp R k M n ⟶ serreFiberCohomologyLocalSystem hp R k M' n where
  app b := (serreFiberCohomologyLocalSystemObjIso hp R k M n b).hom ≫
    HomologicalComplex.homologyMap
      (((_root_.TopCat.toSSet.obj (p.fiber b.as)).chainComplex R).linearYonedaObjMap k ψ) n ≫
      (serreFiberCohomologyLocalSystemObjIso hp R k M' n b).inv
  naturality {b₀ b₁} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    simp only [serreFiberCohomologyLocalSystem_map_mk, Category.assoc, Iso.inv_hom_id_assoc,
      fiberCohomologyTransport_naturality_coeff_assoc]

/-- On the fibre over `b`, the morphism of local systems induced by a map of value modules is the
map it induces on the cohomology of the fibre. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMapCoeff_app {M' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (b : FundamentalGroupoid B) :
    (serreFiberCohomologyLocalSystemMapCoeff hp R k M n ψ).app b =
      (serreFiberCohomologyLocalSystemObjIso hp R k M n b).hom ≫
        HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b.as)).chainComplex R).linearYonedaObjMap k ψ) n ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M' n b).inv :=
  (rfl)

/-- Changing the value module along the identity is the identity morphism of local systems. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMapCoeff_id :
    serreFiberCohomologyLocalSystemMapCoeff hp R k M n (𝟙 M) = 𝟙 _ := by
  ext b : 2
  simp

/-- Changing the value module along a composite is the composite of the changes. -/
@[simp, reassoc]
theorem serreFiberCohomologyLocalSystemMapCoeff_comp {M' M'' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (ψ' : M' ⟶ M'') :
    serreFiberCohomologyLocalSystemMapCoeff hp R k M n (ψ ≫ ψ') =
      serreFiberCohomologyLocalSystemMapCoeff hp R k M n ψ ≫
        serreFiberCohomologyLocalSystemMapCoeff hp R k M' n ψ' := by
  ext b : 2
  simp [HomologicalComplex.homologyMap_comp]

/-! ### Comparison with the transport of a lifting function -/

/-- **Transport on cohomology is inverse to the restriction along the transport of a lifting
function.** If the Serre fibration `p` has a lifting function `Λ`, transport along `γ` on the
cohomology of the fibres, followed by the restriction along the transport map `Λ.transport γ`, is
the identity. -/
@[reassoc (attr := simp)]
theorem fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport
    (Λ : LiftingFunction p.hom) (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ ≫
        _root_.TopCat.singularCohomologyMap (fiberTransport Λ γ) n = 𝟙 _ := by
  -- The lifts of `γ` form a homotopy, in `γ*E`, from the inclusion of the fibre over `b₀` to the
  -- transport followed by the inclusion of the fibre over `b₁`.
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n (TopCat.pathEquiv.symm γ).hom
    (TopCat.pathEquiv.symm γ).hom₀
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap
      (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0) (TopCat.pathEquiv.symm γ).hom₀) n),
    singularCohomologyMap_pullbackFiberι_comp_fiberCohomologyTransport_assoc,
    ← _root_.TopCat.singularCohomologyMap_comp, Category.comp_id,
    (pullbackFiberιHomotopyFiberTransport Λ γ).congr_singularCohomologyMap R k M n]

/-- For a Serre fibration with a lifting function `Λ`, the restriction along the transport map
`Λ.transport γ`, followed by transport along `γ` on the cohomology of the fibres, is the identity.
With `TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport`, the
restriction along `Λ.transport γ` is the inverse of transport along `γ`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_fiberTransport_comp_fiberCohomologyTransport
    (Λ : LiftingFunction p.hom) (γ : Path b₀ b₁) :
    _root_.TopCat.singularCohomologyMap (fiberTransport Λ γ) n ≫
        fiberCohomologyTransport hp R k M n γ = 𝟙 _ := by
  rw [IsIso.eq_inv_of_hom_inv_id
    (fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport hp R k M n Λ γ),
    IsIso.inv_hom_id]

/-- **Restrictions of a class over a subset are flat along the paths in it.** For a subset `S` of
`B` and a path `γ` from `b₀` to `b₁` in `S`, transport along `γ` carries the restriction of a class
of `Hⁿ(p⁻¹(S); M)` to the fibre over `b₀` to its restriction to the fibre over `b₁`. -/
@[reassoc]
theorem singularCohomologyMap_inclusion_comp_fiberCohomologyTransport {S : Set B}
    (γ : Path b₀ b₁) (hγ : ∀ t, γ t ∈ S) :
    _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (_root_.TopCat.ofHom
        (ContinuousMap.inclusion (Set.preimage_mono (f := p)
          (Set.singleton_subset_iff.2 (γ.source ▸ hγ 0))))) n ≫
        fiberCohomologyTransport hp R k M n γ =
      _root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom
        (ContinuousMap.inclusion (Set.preimage_mono (f := p)
          (Set.singleton_subset_iff.2 (γ.target ▸ hγ 1))))) n := by
  -- The base change `γ*E` of `p` along `γ` maps to `p⁻¹(S)`, extending the inclusions of the fibres
  -- over the end points.
  let Φ : _root_.TopCat.of {x : TopCat.I × E // (TopCat.pathEquiv.symm γ).hom x.1 = p x.2} ⟶
      _root_.TopCat.of (p ⁻¹' S) :=
    _root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.2, by rw [Set.mem_preimage, ← x.property]; exact hγ _⟩,
      by fun_prop⟩
  have h (t : TopCat.I) {b : B} (hb : b ∈ S) (ht : (TopCat.pathEquiv.symm γ).hom t = b) :
      _root_.TopCat.ofHom (ContinuousMap.inclusion (Set.preimage_mono (f := p)
        (Set.singleton_subset_iff.2 hb))) = p.pullbackFiberι _ ht ≫ Φ := by
    ext e
    exact congrArg Prod.snd (p.coe_pullbackFiberι_apply _ _ e).symm
  rw [h 0 (γ.source ▸ hγ 0) (TopCat.pathEquiv.symm γ).hom₀,
    h 1 (γ.target ▸ hγ 1) (TopCat.pathEquiv.symm γ).hom₁,
    _root_.TopCat.singularCohomologyMap_comp, _root_.TopCat.singularCohomologyMap_comp,
    Category.assoc, ← (eq_fiberCohomologyTransport_iff hp R k M n γ _).1 rfl]

end Path

section Restriction

variable (C : Set B) (R : Type u) [CommRing R] (hp : serreFibrations p) (M : ModuleCat.{u} R)

/-- The local system of fibre cohomology `b ↦ Hq(p⁻¹(b); R, M)` of a Serre fibration `p`,
restricted to a subspace `C ⊆ B`. -/
abbrev serreFiberCohomologyLocalSystemOn (q : ℕ) :
    LocalCoefficientSystem.{u, u, u} R (TopCat.of C) :=
  (LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M q)

end Restriction

end TauCeti.TopCat

/-! ### Maps of Serre fibrations -/

namespace CategoryTheory.CommSq

open TauCeti TauCeti.TopCat

variable {E B E' B' : TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'}
  (sq : CommSq f p p' g) (hp : serreFibrations p) (hp' : serreFibrations p')
  {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (n : ℕ)

/-- **Functoriality of the local system of fibre cohomology in maps of Serre fibrations.** A
commutative square from `p` to `p'` over `g` maps the pullback along `g` of the local system of
fibre cohomology of `p'` to that of `p`, acting on the fibre over each point by the restriction
along `CommSq.fiberMap`. -/
def serreFiberCohomologyLocalSystemMap :
    (LocalCoefficientSystem.pullback g.hom).obj (serreFiberCohomologyLocalSystem hp' R k M n) ⟶
      serreFiberCohomologyLocalSystem hp R k M n where
  app b :=
    (serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b.as))).hom ≫
      _root_.TopCat.singularCohomologyMap (sq.fiberMap b.as) n ≫
      (serreFiberCohomologyLocalSystemObjIso hp R k M n b).inv
  naturality {b₀ b₁} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    -- The pulled-back functor agrees with `serreFiberCohomologyLocalSystem hp' R k M n` on
    -- `.mk (g b.as)` only up to unfolding `FundamentalGroupoid.map`, so `change` aligns the
    -- endpoints before `rw`.
    change (serreFiberCohomologyLocalSystem hp' R k M n).map
          (Path.Homotopic.Quotient.mk (γ.map g.hom.continuous)) ≫
        ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b₁.as))).hom ≫
          _root_.TopCat.singularCohomologyMap (sq.fiberMap b₁.as) n ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M n b₁).inv) =
      ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b₀.as))).hom ≫
          _root_.TopCat.singularCohomologyMap (sq.fiberMap b₀.as) n ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M n b₀).inv) ≫
        (serreFiberCohomologyLocalSystem hp R k M n).map (Path.Homotopic.Quotient.mk γ)
    rw [serreFiberCohomologyLocalSystem_map_mk, serreFiberCohomologyLocalSystem_map_mk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact fiberCohomologyTransport_naturality hp R k M n sq hp' γ

/-- On the fibre over `b`, the map of local systems induced by a map of Serre fibrations is the
restriction along the map of fibres. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMap_app (b : FundamentalGroupoid B) :
    (sq.serreFiberCohomologyLocalSystemMap hp hp' R k M n).app b =
      (serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b.as))).hom ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b.as) n ≫
        (serreFiberCohomologyLocalSystemObjIso hp R k M n b).inv :=
  (rfl)

/-- When a map of Serre fibrations induces weak homotopy equivalences of all fibres, as for the
base change of a Serre fibration along any map, the induced map of local systems of fibre cohomology
is an isomorphism. -/
theorem isIso_serreFiberCohomologyLocalSystemMap
    (h : ∀ b, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence) :
    IsIso (sq.serreFiberCohomologyLocalSystemMap hp hp' R k M n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  have : IsIso (_root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (sq.fiberMap b.as) n) := (h b.as).isIso_singularCohomologyMap R k M n
  -- Unfold `app b` across the definitional equality `(FundamentalGroupoid.map g.hom).obj b =
  -- .mk (g b.as)` so each factor's domain and codomain match at reducible transparency.
  change IsIso ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b.as))).hom ≫
    _root_.TopCat.singularCohomologyMap (sq.fiberMap b.as) n ≫
    (serreFiberCohomologyLocalSystemObjIso hp R k M n b).inv)
  infer_instance

section OnMap

variable {C : Set B} {C' : Set B'} {gC : TopCat.of C ⟶ TopCat.of C'}
  (hgC : ∀ x : C, (gC x : B') = g x) {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (q : ℕ)

/-- **The morphism of local systems of fibre cohomology induced by a map of Serre fibrations, on
subspaces of the bases.** Let a commutative square map the Serre fibration `p` to `p'` over `g`, and
let `g` restrict to `gC : C ⟶ C'`. The pullback along `gC` of the local system `Hq(F'; M)` of `p'`
on `C'` maps to the local system `Hq(F; M)` of `p` on `C`, acting on the fibre over `x` by the
restriction of the map to the fibres `p⁻¹(x) ⟶ p'⁻¹(g x)`: it is the restriction to `C` of
`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap`. -/
def serreFiberCohomologyLocalSystemOnMap :
    (LocalCoefficientSystem.pullback gC.hom).obj
        (serreFiberCohomologyLocalSystemOn C' R hp' M q) ⟶
      serreFiberCohomologyLocalSystemOn C R hp M q :=
  (LocalCoefficientSystem.pullbackCompIso (X := TopCat.of C) (Y := TopCat.of C') gC.hom
      (ContinuousMap.subtypeVal C')).inv.app
        (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M q) ≫
    eqToHom (congrArg (fun h : C(C, B') ↦ (LocalCoefficientSystem.pullback (X := TopCat.of C) h).obj
      (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M q))
      (ContinuousMap.ext hgC :
        (ContinuousMap.subtypeVal C').comp gC.hom = g.hom.comp (ContinuousMap.subtypeVal C))) ≫
    (LocalCoefficientSystem.pullbackCompIso (X := TopCat.of C) (ContinuousMap.subtypeVal C)
      g.hom).hom.app (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M q) ≫
    (LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
      (sq.serreFiberCohomologyLocalSystemMap hp hp' (ModuleCat.of R R) R M q)

/-- On the fibre over a point `x` of `C`, the morphism of local systems of fibre cohomology induced
by a map of Serre fibrations is the restriction along the map `p⁻¹(x) ⟶ p'⁻¹(g x)` of the fibres,
after the identification of the points `gC x` and `g x`. -/
@[simp]
theorem serreFiberCohomologyLocalSystemOnMap_app
    (x : FundamentalGroupoid (TopCat.of C)) :
    (sq.serreFiberCohomologyLocalSystemOnMap hp hp' hgC M q).app x =
      eqToHom (congrArg (fun b ↦ (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M q).obj
          (FundamentalGroupoid.mk b)) (hgC x.as)) ≫
        (serreFiberCohomologyLocalSystemObjIso hp' (ModuleCat.of R R) R M q
          (.mk (g x.as.val))).hom ≫
        TopCat.singularCohomologyMap (sq.fiberMap x.as.val) q ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M q (.mk x.as.val)).inv := by
  rw [serreFiberCohomologyLocalSystemOnMap]
  -- The fibres of the iterated pullbacks agree only up to unfolding, hence `erw`.
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    LocalCoefficientSystem.pullbackCompIso_inv_app_app,
    LocalCoefficientSystem.pullbackCompIso_hom_app_app, eqToHom_app,
    LocalCoefficientSystem.pullback_map_app, serreFiberCohomologyLocalSystemMap_app,
    Category.id_comp, Category.id_comp]

end OnMap

end CategoryTheory.CommSq

/-! ### Maps of Serre fibrations over the base -/

namespace TauCeti.TopCat

variable {E E' B : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}
  (hp : serreFibrations p) (hp' : serreFibrations p') {A : Type w} [Ring A] (R : ModuleCat.{u} A)
  (k : Type w') [Ring k] [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A)

/-- **The morphism of local systems of fibre cohomology induced by a map over the base.** A map
`f : E ⟶ E'` with `f ≫ p' = p` between Serre fibrations over `B` maps the local system
`b ↦ Hⁿ(p'⁻¹(b); M)` of `p'` to that of `p`, acting on the fibre over each point `b` by the
restriction along the map `p⁻¹(b) ⟶ p'⁻¹(b)` induced by `f`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystemMapOver_app`). It is
`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap` for the square of `f` over the identity
of `B`, read through the identification of the pullback along the identity. -/
def serreFiberCohomologyLocalSystemMapOver (hf : f ≫ p' = p) (n : ℕ) :
    serreFiberCohomologyLocalSystem hp' R k M n ⟶ serreFiberCohomologyLocalSystem hp R k M n :=
  (LocalCoefficientSystem.pullbackIdIso B).inv.app (serreFiberCohomologyLocalSystem hp' R k M n) ≫
    (CommSq.mk (hf.trans (Category.comp_id p).symm)).serreFiberCohomologyLocalSystemMap
      hp hp' R k M n

/-- Over the identity of the base, the map on a subspace is the restriction of the
map of local systems induced by the map of fibrations over that base. -/
lemma pullbackIdIso_inv_app_comp_serreFiberCohomologyLocalSystemOnMap
    (C : Set B) {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (hf : f ≫ p' = p) (q : ℕ) :
    (LocalCoefficientSystem.pullbackIdIso (TopCat.of C)).inv.app
        (serreFiberCohomologyLocalSystemOn C R hp' M q) ≫
      (CommSq.mk (hf.trans (Category.comp_id p).symm)).serreFiberCohomologyLocalSystemOnMap
        hp hp' (gC := 𝟙 (TopCat.of C)) (fun _ ↦ rfl) M q =
    (LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
      (serreFiberCohomologyLocalSystemMapOver hp hp' (ModuleCat.of R R) R M hf q) := by
  unfold serreFiberCohomologyLocalSystemMapOver
  ext x : 2
  -- Both sides act on the fibre over `x` by restriction along the map of fibres of `f`; the fibres
  -- of the iterated pullbacks agree only up to unfolding, hence `erw`.
  erw [NatTrans.comp_app, CommSq.serreFiberCohomologyLocalSystemOnMap_app
    (CommSq.mk (hf.trans (Category.comp_id p).symm)) hp hp' (gC := 𝟙 (TopCat.of C))
      (fun _ ↦ rfl) M q x,
    LocalCoefficientSystem.pullbackIdIso_inv_app_app, LocalCoefficientSystem.pullback_map_app,
    NatTrans.comp_app, LocalCoefficientSystem.pullbackIdIso_inv_app_app,
    CommSq.serreFiberCohomologyLocalSystemMap_app, eqToHom_refl, Category.id_comp]
/-- The map over a fixed base is the map of the identity square after identifying its pullback. -/
lemma serreFiberCohomologyLocalSystemMapOver_def (hf : f ≫ p' = p) (n : ℕ) :
    serreFiberCohomologyLocalSystemMapOver hp hp' R k M hf n =
      (LocalCoefficientSystem.pullbackIdIso B).inv.app
          (serreFiberCohomologyLocalSystem hp' R k M n) ≫
        (CommSq.mk (hf.trans (Category.comp_id p).symm)).serreFiberCohomologyLocalSystemMap
          hp hp' R k M n :=
  (rfl)

/-- On the fibre over `b`, the morphism of local systems of fibre cohomology induced by a map `f`
over the base is the restriction along the map `p⁻¹(b) ⟶ p'⁻¹(b)` induced by `f`. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMapOver_app (hf : f ≫ p' = p) (n : ℕ)
    (b : FundamentalGroupoid B) :
    (serreFiberCohomologyLocalSystemMapOver hp hp' R k M hf n).app b =
      (serreFiberCohomologyLocalSystemObjIso hp' R k M n b).hom ≫
        _root_.TopCat.singularCohomologyMap (f.preimageMap hf {b.as}) n ≫
        (serreFiberCohomologyLocalSystemObjIso hp R k M n b).inv := by
  rw [serreFiberCohomologyLocalSystemMapOver_def, NatTrans.comp_app,
    CommSq.serreFiberCohomologyLocalSystemMap_app,
    LocalCoefficientSystem.pullbackIdIso_inv_app_app, CommSq.fiberMap_eq_preimageMap _ hf]
  -- The leading identity is on the fibre of the pullback of the local system of `p'` along `𝟙 B`,
  -- which is the fibre of `p'` over the same point only up to unfolding the pullback, so
  -- `rw [Category.id_comp]` does not see it and the identity is removed definitionally.
  exact Category.id_comp _

/-- The identity of `E` induces the identity morphism of local systems of fibre cohomology. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMapOver_id (n : ℕ) :
    serreFiberCohomologyLocalSystemMapOver hp hp R k M (f := 𝟙 E) (Category.id_comp p) n = 𝟙 _ := by
  ext b : 2
  rw [serreFiberCohomologyLocalSystemMapOver_app, TopCat.Hom.preimageMap_id,
    _root_.TopCat.singularCohomologyMap_id, Category.id_comp, Iso.hom_inv_id, NatTrans.id_app]

/-- The morphisms of local systems of fibre cohomology induced by maps over the base compose, in
the opposite order: the morphism induced by `f ≫ f'` is that induced by `f'` followed by that
induced by `f`. -/
@[reassoc (attr := simp)]
theorem serreFiberCohomologyLocalSystemMapOver_comp_serreFiberCohomologyLocalSystemMapOver
    {E'' : TopCat.{u}} {p'' : E'' ⟶ B} {f' : E' ⟶ E''} (hp'' : serreFibrations p'')
    (hf : f ≫ p' = p) (hf' : f' ≫ p'' = p') (n : ℕ) :
    serreFiberCohomologyLocalSystemMapOver hp' hp'' R k M hf' n ≫
        serreFiberCohomologyLocalSystemMapOver hp hp' R k M hf n =
      serreFiberCohomologyLocalSystemMapOver hp hp'' R k M (f := f ≫ f')
        (by rw [Category.assoc, hf', hf]) n := by
  ext b : 2
  simp only [NatTrans.comp_app, serreFiberCohomologyLocalSystemMapOver_app,
    ← TopCat.Hom.preimageMap_comp_preimageMap _ _ hf hf', _root_.TopCat.singularCohomologyMap_comp,
    Category.assoc, Iso.inv_hom_id_assoc]

end TauCeti.TopCat

/-! ### Base change -/

namespace TauCeti.TopCat

variable {E B B' : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [Ring A]
  (R : ModuleCat.{u} A) (k : Type w') [Ring k] [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A)
  (g : B' ⟶ B) (n : ℕ)

/-- **The local system of fibre cohomology of a base change.** For a Serre fibration `p : E ⟶ B`
and a map `g : B' ⟶ B`, the pullback along `g` of the local system `b ↦ Hⁿ(p⁻¹(b); M)` of fibre
cohomology of `p` is the local system `b' ↦ Hⁿ((B' ×_B E)_{b'}; M)` of the base change
`B' ×_B E ⟶ B'`: the fibre of the base change over `b'` is the fibre of `p` over `g b'`. -/
def serreFiberCohomologyLocalSystemPullbackFstIso :
    (LocalCoefficientSystem.pullback g.hom).obj (serreFiberCohomologyLocalSystem hp R k M n) ≅
      serreFiberCohomologyLocalSystem (mem_serreFibrations_pullbackFst hp g) R k M n :=
  haveI := CommSq.isIso_serreFiberCohomologyLocalSystemMap
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq
    (mem_serreFibrations_pullbackFst hp g) hp R k M n
    (isWeakHomotopyEquivalence_fiberMap_pullbackSnd g p)
  asIso (CommSq.serreFiberCohomologyLocalSystemMap
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq
    (mem_serreFibrations_pullbackFst hp g) hp R k M n)

/-- On the fibre over `b'`, the identification
`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso` is the restriction along the
identification `TopCat.Hom.fiberPullbackFstIso` of the fibre of the base change over `b'` with the
fibre of `p` over `g b'`. -/
@[simp]
theorem serreFiberCohomologyLocalSystemPullbackFstIso_hom_app (b' : FundamentalGroupoid B') :
    (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g n).hom.app b' =
      (serreFiberCohomologyLocalSystemObjIso hp R k M n (.mk (g b'.as))).hom ≫
        _root_.TopCat.singularCohomologyMap (p.fiberPullbackFstIso g b'.as).hom n ≫
        (serreFiberCohomologyLocalSystemObjIso (mem_serreFibrations_pullbackFst hp g) R k M n
          b').inv := by
  rw [serreFiberCohomologyLocalSystemPullbackFstIso, asIso_hom,
    CommSq.serreFiberCohomologyLocalSystemMap_app, CommSq.fiberMap_pullbackSnd]

/-- **The local system of fibre cohomology of a base change is natural in maps over the base.** For
a map `f` over `B` between Serre fibrations `p` and `p'`, the identifications
`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso` of the local systems of fibre
cohomology of the base changes along `g` carry the pullback along `g` of the morphism
`TauCeti.TopCat.serreFiberCohomologyLocalSystemMapOver` induced by `f` to the morphism induced by
the base change of `f`. -/
@[reassoc]
theorem serreFiberCohomologyLocalSystemPullbackFstIso_hom_naturality {E' : TopCat.{u}}
    {p' : E' ⟶ B} {f : E ⟶ E'} (hp' : serreFibrations p') (hf : f ≫ p' = p) :
    (LocalCoefficientSystem.pullback g.hom).map
          (serreFiberCohomologyLocalSystemMapOver hp hp' R k M hf n) ≫
        (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g n).hom =
      (serreFiberCohomologyLocalSystemPullbackFstIso hp' R k M g n).hom ≫
        serreFiberCohomologyLocalSystemMapOver (mem_serreFibrations_pullbackFst hp g)
          (mem_serreFibrations_pullbackFst hp' g) R k M
          (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) n := by
  ext b' : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, LocalCoefficientSystem.pullback_map_app,
    serreFiberCohomologyLocalSystemMapOver_app, serreFiberCohomologyLocalSystemMapOver_app,
    serreFiberCohomologyLocalSystemPullbackFstIso_hom_app,
    serreFiberCohomologyLocalSystemPullbackFstIso_hom_app]
  -- The image of `b'` in the fundamental groupoid of `B` is the point `g b'.as` only up to
  -- unfolding `FundamentalGroupoid.map`, so `change` states the fibres of both sides at that point.
  change ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b'.as))).hom ≫
      _root_.TopCat.singularCohomologyMap (f.preimageMap hf {g b'.as}) n ≫
      (serreFiberCohomologyLocalSystemObjIso hp R k M n (.mk (g b'.as))).inv) ≫ _ =
    ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b'.as))).hom ≫ _) ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← _root_.TopCat.singularCohomologyMap_comp_assoc,
    ← _root_.TopCat.singularCohomologyMap_comp_assoc,
    TopCat.Hom.preimageMap_pullbackMapOfCompEq_comp_fiberPullbackFstIso_hom g hf b'.as]

end TauCeti.TopCat
