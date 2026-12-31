/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.OrthogonalQuotient
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.RationalComponents
public import Mathlib.Topology.Connected.Clopen
import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Connected components of the adelic quotients of `GL₂` by `SO(2)` and by `O(2)`

For an open subgroup `U` of `GL₂(𝔸_f)`, the finite component of a matrix induces bijections

* `π₀(GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U) ≃ GL₂(ℚ)^+\GL₂(𝔸_f)/U`, on representatives whose real component has
  positive determinant, and
* `π₀(GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U) ≃ GL₂(ℚ)\GL₂(𝔸_f)/U`.

By the determinant the two sets of double cosets are `𝔸_f^×/ℚ_{>0} det U` and `𝔸_f^×/ℚ^× det U`
(`TauCeti.AdelicExamples.GL2.componentsEquiv` and
`TauCeti.AdelicExamples.GL2.rationalComponentsEquiv`), and at principal level `N` they are
`(ℤ/N)^×` and `(ℤ/N)^×/{±1}`. So passing from `SO(2)` to `O(2)` can identify connected components:
on `π₀` the projection is the map `GL₂(ℚ)^+\GL₂(𝔸_f)/U → GL₂(ℚ)\GL₂(𝔸_f)/U`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.connectedComponentsLevelSpaceEquiv`: the connected components of the
  level space `X_U`.
* `TauCeti.AdelicExamples.GL2.connectedComponentsAdelicQuotientEquiv`: the connected components of
  `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U`.
* `TauCeti.AdelicExamples.GL2.connectedComponentsOrthogonalAdelicQuotientEquiv`: the connected
  components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U`.

## Main results

* `TauCeti.AdelicExamples.GL2.connectedComponentsOrthogonalAdelicQuotientEquiv_quotientMapOfLERight`:
  the effect on connected components of the projection from the quotient by `ℝ^×SO(2)` to the
  quotient by `ℝ^×O(2)`.
* `TauCeti.AdelicExamples.GL2.componentsPrincipalLevelEquiv_levelConj`: at principal level `N` the
  involution of the level space changes the sign of the index in `(ℤ/N)^×` of a component. For
  `N ≥ 3` it has no fixed point (`TauCeti.AdelicExamples.GL2.levelConj_principalLevel_ne_self`).
* `TauCeti.AdelicExamples.GL2.card_connectedComponents_adelicQuotient_principalLevel` and
  `TauCeti.AdelicExamples.GL2.card_connectedComponents_orthogonalAdelicQuotient_principalLevel`: at
  principal level `N` the quotient by `ℝ^×SO(2)` has `φ(N)` connected components, and for `N ≥ 3`
  the quotient by `ℝ^×O(2)` has `φ(N)/2`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Theorem 5.17,
  pp. 59–61.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction NumberField Topology
open TauCeti.AdelicGL2 TauCeti.UpperLowerHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-! ### Continuous maps to a discrete space with connected fibres -/

section ConnectedFibres

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y] {f : X → Y}

/-- A continuous map to a discrete space with connected fibres identifies the connected components
of the source with the points of the target. -/
private def connectedComponentsEquivOfFibres (hf : Continuous f)
    (hconn : ∀ y, IsConnected (f ⁻¹' {y})) : ConnectedComponents X ≃ Y :=
  ConnectedComponents.equivOfIsClopenOfIsConnected (fun y ↦ (isClopen_discrete {y}).preimage hf)
    (pairwise_disjoint_fiber f) (Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨f x, Set.mem_singleton _⟩) hconn

private theorem connectedComponentsEquivOfFibres_mk (hf : Continuous f)
    (hconn : ∀ y, IsConnected (f ⁻¹' {y})) (x : X) :
    connectedComponentsEquivOfFibres hf hconn (.mk x) = f x :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ x (Set.mem_singleton _)

end ConnectedFibres

/-! ### The level space and the quotient by `ℝ^×SO(2)` -/

variable (U) in
/-- The map from the level space `X_U` to the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U`, sending the
class of `(z, a)` to the double coset of `a`. For open `U` these double cosets are the connected
components of `X_U`; see `connectedComponentsLevelSpaceEquiv`. -/
def levelSpaceToComponents : LevelSpace U → Components U :=
  Quotient.lift (fun x ↦ DoubleCoset.mk glPosRat U x.2) fun x y hxy ↦ by
    obtain ⟨q, hq, u, hu, -, h₂⟩ := (levelSetoid_def U).1 hxy
    exact DoubleCoset.eq.2 ⟨_, mem_glPosRat_iff.2 ⟨q, hq, rfl⟩, u, hu, h₂⟩

/-- `levelSpaceToComponents` sends the class of `(z, a)` to the double coset of `a`. -/
@[simp]
theorem levelSpaceToComponents_mk (x : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    levelSpaceToComponents U (Quotient.mk _ x) = DoubleCoset.mk glPosRat U x.2 :=
  (rfl)

/-- `levelSpaceToComponents` is continuous. -/
@[fun_prop]
theorem continuous_levelSpaceToComponents : Continuous (levelSpaceToComponents U) :=
  ((DoubleCoset.isOpenQuotientMap_mk _ _).continuous.comp continuous_snd).quotient_lift _

/-- The fibre of `levelSpaceToComponents` over the double coset of `g` is the image of
`componentMap U g`. -/
theorem levelSpaceToComponents_preimage_singleton_mk (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    levelSpaceToComponents U ⁻¹' {DoubleCoset.mk glPosRat U g} = Set.range (componentMap U g) := by
  ext x
  constructor
  · induction x using Quotient.inductionOn with | _ x
    intro hx
    rw [Set.mem_preimage, Set.mem_singleton_iff, levelSpaceToComponents_mk] at hx
    exact mk_mem_range_componentMap U hx.symm x.1
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with | _ z
    rw [componentMap_mk]
    exact levelSpaceToComponents_mk _

/-- **The connected components of the level space.** For open `U`, the connected components of `X_U`
are in bijection with the double cosets `GL₂(ℚ)^+\GL₂(𝔸_f)/U`. -/
def connectedComponentsLevelSpaceEquiv
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    ConnectedComponents (LevelSpace U) ≃ Components U :=
  have := DoubleCoset.discreteTopology_quotient glPosRat hU
  connectedComponentsEquivOfFibres continuous_levelSpaceToComponents fun c ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep c
    exact levelSpaceToComponents_preimage_singleton_mk g ▸
      isConnected_range (continuous_componentMap U g)

/-- The connected component of the class of `(z, a)` corresponds to the double coset of `a`. -/
@[simp]
theorem connectedComponentsLevelSpaceEquiv_mk
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (x : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    connectedComponentsLevelSpaceEquiv hU (.mk (Quotient.mk _ x)) =
      DoubleCoset.mk glPosRat U x.2 := by
  have := DoubleCoset.discreteTopology_quotient glPosRat hU
  rw [connectedComponentsLevelSpaceEquiv, connectedComponentsEquivOfFibres_mk,
    levelSpaceToComponents_mk]

/-- **The connected components of the adelic quotient by `ℝ^×SO(2)`.** For open `U`, the connected
components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U` are in bijection with the double cosets
`GL₂(ℚ)^+\GL₂(𝔸_f)/U`. -/
def connectedComponentsAdelicQuotientEquiv
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    ConnectedComponents (AdelicQuotient U) ≃ Components U :=
  (adelicQuotientHomeomorph U).connectedComponentsCongr.toEquiv.trans
    (connectedComponentsLevelSpaceEquiv hU)

/-- If `det x_∞ > 0`, the connected component of the class of `x` corresponds to the double coset of
`x_f` for `GL₂(ℚ)^+`. -/
theorem connectedComponentsAdelicQuotientEquiv_mk
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) {x : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (hx : 0 < (glEquiv x).1.det.val) :
    connectedComponentsAdelicQuotientEquiv hU
        (.mk (DoubleCoset.mk ofRat.range (adelicLevel U) x)) =
      DoubleCoset.mk glPosRat U (glEquiv x).2 := by
  rw [connectedComponentsAdelicQuotientEquiv, Equiv.trans_apply, Homeomorph.coe_toEquiv,
    Homeomorph.connectedComponentsCongr_mk, adelicQuotientHomeomorph_mk hx,
    connectedComponentsLevelSpaceEquiv_mk]

/-! ### The quotient by `ℝ^×O(2)` -/

variable (U) in
/-- The map from `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U` to the double cosets `GL₂(ℚ)\GL₂(𝔸_f)/U`, sending the
class of `x` to the double coset of `x_f`. For open `U` these double cosets are the connected
components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U`; see
`connectedComponentsOrthogonalAdelicQuotientEquiv`. -/
def orthogonalAdelicQuotientToRationalComponents :
    OrthogonalAdelicQuotient U → RationalComponents U :=
  DoubleCoset.quotientMap ((MonoidHom.snd _ _).comp glEquiv.toMonoidHom)
    (by
      rintro _ ⟨γ, rfl⟩
      exact mem_glRat_iff.2 ⟨γ, (congrArg Prod.snd (glEquiv_ofRat γ)).symm⟩)
    fun _ hx ↦ (mem_orthogonalAdelicLevel_iff.1 hx).2

/-- `orthogonalAdelicQuotientToRationalComponents` sends the class of `x` to the double coset
of `x_f`. -/
@[simp]
theorem orthogonalAdelicQuotientToRationalComponents_mk (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    orthogonalAdelicQuotientToRationalComponents U
        (DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x) =
      DoubleCoset.mk glRat U (glEquiv x).2 :=
  DoubleCoset.quotientMap_apply_mk _ _ x

/-- `orthogonalAdelicQuotientToRationalComponents` is continuous. -/
@[fun_prop]
theorem continuous_orthogonalAdelicQuotientToRationalComponents :
    Continuous (orthogonalAdelicQuotientToRationalComponents U) :=
  (DoubleCoset.isOpenQuotientMap_mk _ _).isQuotientMap.continuous_iff.2 <|
    ((DoubleCoset.isOpenQuotientMap_mk _ _).continuous.comp
      (continuous_snd.comp continuous_glEquiv)).congr fun x ↦
        (orthogonalAdelicQuotientToRationalComponents_mk x).symm

/-- The fibre of `orthogonalAdelicQuotientToRationalComponents` over the double coset of `g` is
connected: it is the image of `ℍ` under `z ↦ [(z, g)]`. -/
private theorem isConnected_preimage_singleton_mk (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    IsConnected
      (orthogonalAdelicQuotientToRationalComponents U ⁻¹' {DoubleCoset.mk glRat U g}) := by
  let f (z : ℍ) : OrthogonalAdelicQuotient U := DoubleCoset.mk ofRat.range _
    (glEquiv.symm (sectionGL (ofUpperHalfPlane z), g))
  have hf : Continuous f := (DoubleCoset.isOpenQuotientMap_mk _ _).continuous.comp <|
    continuous_glEquiv_symm.comp <|
      (continuous_sectionGL.comp continuous_ofUpperHalfPlane).prodMk continuous_const
  convert isConnected_range hf
  ext q
  constructor
  · obtain ⟨x, rfl⟩ := (DoubleCoset.isOpenQuotientMap_mk _ _).surjective q
    intro hx
    rw [Set.mem_preimage, Set.mem_singleton_iff,
      orthogonalAdelicQuotientToRationalComponents_mk] at hx
    obtain ⟨_, hγ, u, hu, h⟩ := DoubleCoset.eq.1 hx.symm
    obtain ⟨γ, rfl⟩ := mem_glRat_iff.1 hγ
    refine ⟨(GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)⁻¹ • (glEquiv x).1 • UpperHalfPlane.I,
      orthogonalAdelicQuotient_mk_eq_mk_iff.2 ⟨γ, u, hu, ?_, ?_⟩⟩
    · rw [MulEquiv.apply_symm_apply, sectionGL_ofUpperHalfPlane_smul_I, smul_inv_smul]
    · rw [MulEquiv.apply_symm_apply, h]
  · rintro ⟨z, rfl⟩
    rw [Set.mem_preimage, orthogonalAdelicQuotientToRationalComponents_mk,
      MulEquiv.apply_symm_apply]
    exact Set.mem_singleton _

/-- **The connected components of the adelic quotient by `ℝ^×O(2)`.** For open `U`, the connected
components of `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U` are in bijection with the double cosets
`GL₂(ℚ)\GL₂(𝔸_f)/U`, by the class of the finite component. -/
def connectedComponentsOrthogonalAdelicQuotientEquiv
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    ConnectedComponents (OrthogonalAdelicQuotient U) ≃ RationalComponents U :=
  have := DoubleCoset.discreteTopology_quotient glRat hU
  connectedComponentsEquivOfFibres continuous_orthogonalAdelicQuotientToRationalComponents
    fun c ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep c
      exact isConnected_preimage_singleton_mk g

/-- The connected component of the class of `x` corresponds to the double coset of `x_f`
for `GL₂(ℚ)`. -/
@[simp]
theorem connectedComponentsOrthogonalAdelicQuotientEquiv_mk
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    connectedComponentsOrthogonalAdelicQuotientEquiv hU
        (.mk (DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x)) =
      DoubleCoset.mk glRat U (glEquiv x).2 := by
  have := DoubleCoset.discreteTopology_quotient glRat hU
  rw [connectedComponentsOrthogonalAdelicQuotientEquiv, connectedComponentsEquivOfFibres_mk,
    orthogonalAdelicQuotientToRationalComponents_mk]

/-- **Connected components for `SO(2)` and `O(2)`.** For open `U`, the projection
`GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U → GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U` corresponds on connected components to the
projection `GL₂(ℚ)^+\GL₂(𝔸_f)/U → GL₂(ℚ)\GL₂(𝔸_f)/U`. -/
theorem connectedComponentsOrthogonalAdelicQuotientEquiv_quotientMapOfLERight
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (q : AdelicQuotient U) :
    connectedComponentsOrthogonalAdelicQuotientEquiv hU
        (.mk (DoubleCoset.quotientMapOfLERight ofRat.range
          (adelicLevel_le_orthogonalAdelicLevel U) q)) =
      DoubleCoset.quotientMapOfLELeft glPosRat_le_glRat U
        (connectedComponentsAdelicQuotientEquiv hU (.mk q)) := by
  obtain ⟨x, hx, rfl⟩ := exists_det_pos_mk_eq q
  rw [DoubleCoset.quotientMapOfLERight_apply_mk,
    connectedComponentsOrthogonalAdelicQuotientEquiv_mk,
    connectedComponentsAdelicQuotientEquiv_mk hU hx, DoubleCoset.quotientMapOfLELeft_apply_mk]

/-! ### Principal level -/

/-- **The involution at principal level** `N`: if the component of `x` is indexed by
`a ∈ (ℤ/N)^×`, then that of `levelConj _ x` is indexed by `-a`. -/
@[simp]
theorem componentsPrincipalLevelEquiv_levelConj (N : ℕ) [NeZero N]
    (x : LevelSpace (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}))) :
    componentsPrincipalLevelEquiv N (levelSpaceToComponents _ (levelConj _ x)) =
      -componentsPrincipalLevelEquiv N (levelSpaceToComponents _ x) := by
  induction x using Quotient.inductionOn with | _ x
  rw [levelConj_mk, levelSpaceToComponents_mk, levelSpaceToComponents_mk,
    componentsPrincipalLevelEquiv_ratJ_mul]

/-- For `N ≥ 3` the involution of the level space at principal level `N` has no fixed point, since
it preserves no connected component. -/
theorem levelConj_principalLevel_ne_self {N : ℕ} (hN : 2 < N)
    (x : LevelSpace (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}))) : levelConj _ x ≠ x := by
  have : NeZero N := ⟨by lia⟩
  have : Fact (2 < N) := ⟨hN⟩
  intro h
  have h' := componentsPrincipalLevelEquiv_levelConj N x
  rw [h, eq_comm, ← neg_one_mul, mul_eq_right] at h'
  exact ZMod.neg_one_ne_one (congrArg Units.val h')

/-- At principal level `N` the quotient by `ℝ^×SO(2)` has `φ(N)` connected components. -/
theorem card_connectedComponents_adelicQuotient_principalLevel (N : ℕ) [NeZero N] :
    Nat.card (ConnectedComponents
      (AdelicQuotient (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})))) = N.totient := by
  rw [Nat.card_congr (connectedComponentsAdelicQuotientEquiv
    (isOpen_principalLevel ℚ (Fin 2) (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))),
    card_components_principalLevel]

/-- For `N ≥ 3` the quotient by `ℝ^×O(2)` at principal level `N` has `φ(N)/2` connected components,
half as many as the quotient by `ℝ^×SO(2)`. -/
theorem card_connectedComponents_orthogonalAdelicQuotient_principalLevel {N : ℕ} (hN : 2 < N) :
    Nat.card (ConnectedComponents
      (OrthogonalAdelicQuotient (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})))) * 2 =
      N.totient := by
  have : NeZero N := ⟨by lia⟩
  rw [Nat.card_congr (connectedComponentsOrthogonalAdelicQuotientEquiv
    (isOpen_principalLevel ℚ (Fin 2) (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))),
    card_rationalComponents_principalLevel_mul_two N hN]

end AdelicExamples.GL2

end TauCeti
