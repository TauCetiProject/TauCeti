/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Quotient
public import TauCeti.Topology.Covering.BalancedProduct.ConnectedComponents
import TauCeti.Topology.Connected.Clopen

/-!
# The connected components of adelic quotients

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `U` be an open subgroup of the finite adelic points `G(𝔸_{K,f})`. Suppose that the rational
points `G(K)` act on a connected space `E`, and form the orbit space `G(K)\(E × G(𝔸_{K,f})/U)` of
the diagonal action. The class `[e, x U]` determines the double coset of `x` in the class set
`G(K)\G(𝔸_{K,f})/U`, and this identifies the set of connected components of the orbit space with the
class set. The component of `[e, x U]` consists of the classes `[e', x U]` for `e'` in `E`. Two
points `e'` and `e''` give the same class exactly when they lie in one orbit of the arithmetic group
`Γ_{x,U} = G(K) ∩ x U x⁻¹` (`TauCeti.AdelicPoints.levelArithmetic x U`), so the components are the
quotients `Γ_{x,U}\E`.

The level quotient `X_U = G(K)\G(𝔸_K)/K_∞U` behaves in the same way if `G(K_∞)/K_∞` is connected.
For `G` connected reductive over a number field this covers the arithmetic locally symmetric
spaces, where `K_∞` is a maximal compact subgroup times the identity component of the real points of
the split centre: then `G(K_∞)/K_∞` is diffeomorphic to a Euclidean space, although `G(K_∞)` can be
disconnected.

The connectedness hypothesis cannot be dropped: for `G = GL₂` over `ℚ` and the union `E` of the
upper and the lower half plane, the components are indexed by the double cosets of `GL₂(ℚ)^+`
instead of `GL₂(ℚ)`. For general `E` see `TauCeti.BalancedProduct.connectedComponentsEquiv`.

## Main declarations

* `TauCeti.AdelicPoints.connectedComponent_mk_mk`: the component of `[e, x U]` is the set of all
  `[e', x U]`.
* `TauCeti.AdelicPoints.connectedComponentsEquivClassSet`: the connected components of
  `G(K)\(E × G(𝔸_{K,f})/U)` are the double cosets `G(K)\G(𝔸_{K,f})/U`.
* `TauCeti.AdelicPoints.LevelQuotient.connectedComponentsEquivClassSet`: the connected components of
  `X_U` are the double cosets `G(K)\G(𝔸_{K,f})/U`, and
  `TauCeti.AdelicPoints.LevelQuotient.preimage_toClassSet_eq_connectedComponent`: they are the
  fibres of the map `X_U → G(K)\G(𝔸_{K,f})/U`.

The stabilizers in `G(K)` of the points `(e, x U)` are computed in
`TauCeti.AdelicPoints.stabilizer_prodMk_mk`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public section

open IsDedekindDomain MulAction Set

namespace TauCeti.AdelicPoints

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H] {U : Subgroup (FiniteAdelicPoints R K H)}

/-! ### The quotients `G(K)\(E × G(𝔸_{K,f})/U)` -/

section BalancedProduct

variable {E : Type*} [MulAction (WithConv (H →ₐ[K] K)) E] [TopologicalSpace E]

/-- **The connected components of `G(K)\(E × G(𝔸_{K,f})/U)`.** For open `U` and preconnected `E`,
the connected component of `[e, x U]` consists of the classes `[e', x U]` for `e'` in `E`. -/
theorem connectedComponent_mk_mk [PreconnectedSpace E]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (e : E) (x : FiniteAdelicPoints R K H) :
    connectedComponent
        (BalancedProduct.mk (WithConv (H →ₐ[K] K)) e (x : FiniteAdelicPoints R K H ⧸ U)) =
      range fun e' : E ↦
        BalancedProduct.mk (WithConv (H →ₐ[K] K)) e' (x : FiniteAdelicPoints R K H ⧸ U) := by
  have := discreteTopology_orbitRelQuotient hU
  rw [← BalancedProduct.range_orbitRelQuotientStabilizerMap_eq_connectedComponent,
    ← Quotient.mk_surjective.range_comp]
  exact congrArg range (funext (TauCeti.MulAction.orbitRelQuotientStabilizerMap_mk _))

/-- **The set of connected components of `G(K)\(E × G(𝔸_{K,f})/U)`.** For open `U` and connected
`E`, it is the class set `G(K)\G(𝔸_{K,f})/U`. -/
noncomputable def connectedComponentsEquivClassSet [ConnectedSpace E]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    ConnectedComponents
        (BalancedProduct (WithConv (H →ₐ[K] K)) E (FiniteAdelicPoints R K H ⧸ U)) ≃ ClassSet U :=
  have := discreteTopology_orbitRelQuotient hU
  BalancedProduct.connectedComponentsEquivOrbitRelQuotient.trans
    (doubleCosetEquivOrbitRelQuotient U).symm

/-- The component of `[e, x U]` corresponds to the double coset of `x`. -/
@[simp]
theorem connectedComponentsEquivClassSet_mk [ConnectedSpace E]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (e : E) (x : FiniteAdelicPoints R K H) :
    connectedComponentsEquivClassSet (E := E) hU
        (BalancedProduct.mk (WithConv (H →ₐ[K] K)) e (x : FiniteAdelicPoints R K H ⧸ U)) =
      DoubleCoset.mk (finiteDiagonal R K H).range U x := by
  have := discreteTopology_orbitRelQuotient hU
  rw [connectedComponentsEquivClassSet, Equiv.trans_apply,
    BalancedProduct.connectedComponentsEquivOrbitRelQuotient_coe, BalancedProduct.orbitProj_mk,
    ← Quotient.mk''_eq_mk, doubleCosetEquivOrbitRelQuotient_symm_mk]

/-- The double coset of `x` corresponds to the component of `[e, x U]`, for every point `e`
of `E`. -/
theorem connectedComponentsEquivClassSet_symm_mk [ConnectedSpace E]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (e : E) (x : FiniteAdelicPoints R K H) :
    (connectedComponentsEquivClassSet (E := E) hU).symm
        (DoubleCoset.mk (finiteDiagonal R K H).range U x) =
      (BalancedProduct.mk (WithConv (H →ₐ[K] K)) e (x : FiniteAdelicPoints R K H ⧸ U)) := by
  rw [Equiv.symm_apply_eq, connectedComponentsEquivClassSet_mk]

end BalancedProduct

/-! ### Level quotients -/

namespace LevelQuotient

variable {Kinf : Subgroup (InfinitePoints K H)}

/-- The fibres of the map `X_U → G(K)\G(𝔸_{K,f})/U` are connected if `G(K_∞)/K_∞` is. -/
theorem isConnected_preimage_toClassSet [ConnectedSpace (InfinitePoints K H ⧸ Kinf)]
    (c : ClassSet U) : IsConnected (toClassSet U Kinf ⁻¹' {c}) := by
  obtain ⟨x, rfl⟩ := (DoubleCoset.isOpenQuotientMap_mk _ _).surjective c
  -- The fibre over the double coset of `x` is the image of `g K_∞ ↦ [(g, x)]`.
  let f (g : InfinitePoints K H) : LevelQuotient U Kinf :=
    mk U Kinf ((prodContinuousMulEquiv R K H).symm (g, x))
  have hproj (g : InfinitePoints K H) :
      infiniteProjection R K H ((prodContinuousMulEquiv R K H).symm (g, x)) = g ∧
        finiteProjection R K H ((prodContinuousMulEquiv R K H).symm (g, x)) = x := by
    simpa only [Prod.ext_iff, prodContinuousMulEquiv_apply] using
      (prodContinuousMulEquiv R K H).apply_symm_apply (g, x)
  have hf : Continuous f := (continuous_mk U Kinf).comp <|
    (prodContinuousMulEquiv R K H).symm.continuous.comp (.prodMk_left x)
  have hlift (g g' : InfinitePoints K H) (h : QuotientGroup.leftRel Kinf g g') : f g = f g' :=
    mk_eq_mk_iff_projection.2 ⟨1, g⁻¹ * g', QuotientGroup.leftRel_apply.1 h, 1, U.one_mem, by
      simp [hproj]⟩
  convert isConnected_range (hf.quotient_lift hlift)
  rw [← Quotient.mk_surjective.range_comp]
  ext q
  obtain ⟨y, rfl⟩ := mk_surjective U Kinf q
  rw [mem_preimage, toClassSet_mk, mem_singleton_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨_, ⟨γ, rfl⟩, u, hu, h⟩
    exact ⟨infiniteDiagonal K H γ * infiniteProjection R K H y, .symm <|
      mk_eq_mk_iff_projection.2 ⟨γ, 1, Kinf.one_mem, u, hu, by rw [(hproj _).1, mul_one],
        (hproj _).2.trans h⟩⟩
  · rintro ⟨g, hg⟩
    obtain ⟨γ, -, -, u, hu, -, h⟩ := mk_eq_mk_iff_projection.1 hg.symm
    exact ⟨_, ⟨γ, rfl⟩, u, hu, (hproj g).2.symm.trans h⟩

/-- **The set of connected components of a level quotient.** For open `U` and connected
`G(K_∞)/K_∞`, the connected components of `X_U = G(K)\G(𝔸_K)/K_∞U` are in bijection with the class
set `G(K)\G(𝔸_{K,f})/U`. -/
noncomputable def connectedComponentsEquivClassSet [ConnectedSpace (InfinitePoints K H ⧸ Kinf)]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    ConnectedComponents (LevelQuotient U Kinf) ≃ ClassSet U :=
  have := DoubleCoset.discreteTopology_quotient (finiteDiagonal R K H).range hU
  ConnectedComponents.equivOfContinuousOfIsConnectedFiber (continuous_toClassSet U Kinf)
    isConnected_preimage_toClassSet

/-- The component of a point `q` of `X_U` corresponds to the image of `q` in the class set. -/
@[simp]
theorem connectedComponentsEquivClassSet_coe [ConnectedSpace (InfinitePoints K H ⧸ Kinf)]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (q : LevelQuotient U Kinf) :
    connectedComponentsEquivClassSet hU (q : ConnectedComponents (LevelQuotient U Kinf)) =
      toClassSet U Kinf q := by
  have := DoubleCoset.discreteTopology_quotient (finiteDiagonal R K H).range hU
  exact ConnectedComponents.equivOfContinuousOfIsConnectedFiber_mk _ _ q

/-- The double coset of the finite component of `x` corresponds to the component of the class
of `x`. -/
@[simp]
theorem connectedComponentsEquivClassSet_symm_mk [ConnectedSpace (InfinitePoints K H ⧸ Kinf)]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (x : FiniteAdelicPoints R K H) :
    (connectedComponentsEquivClassSet (Kinf := Kinf) hU).symm
        (DoubleCoset.mk (finiteDiagonal R K H).range U x) = mk U Kinf (finiteEmbed R K H x) := by
  rw [Equiv.symm_apply_eq, connectedComponentsEquivClassSet_coe, toClassSet_mk,
    finiteProjection_finiteEmbed]

/-- For open `U` and connected `G(K_∞)/K_∞`, the connected component of a point of `X_U` is its
fibre for the map to the class set. -/
theorem preimage_toClassSet_eq_connectedComponent [ConnectedSpace (InfinitePoints K H ⧸ Kinf)]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (q : LevelQuotient U Kinf) :
    toClassSet U Kinf ⁻¹' {toClassSet U Kinf q} = connectedComponent q := by
  ext p
  rw [mem_preimage, mem_singleton_iff, ← ConnectedComponents.coe_eq_coe',
    ← (connectedComponentsEquivClassSet hU).apply_eq_iff_eq, connectedComponentsEquivClassSet_coe,
    connectedComponentsEquivClassSet_coe]

end LevelQuotient

end TauCeti.AdelicPoints
