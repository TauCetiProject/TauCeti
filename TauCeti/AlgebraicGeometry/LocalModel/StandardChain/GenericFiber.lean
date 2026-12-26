/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Order.Fin.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.AlgebraicGeometry.Grassmannian.Smooth
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# The generic diagonal of a standard lattice chain

After the period parameter becomes a unit, the standard lattice bases identify all lattices
with one common free module. In these coordinates, chain compatibility is cyclic inclusion,
so all the submodules agree. This identifies the affine points of the incidence scheme with
one Grassmannian, over arbitrary coefficient algebras where the parameter is invertible.
The coefficient algebras need not be fields or reduced. The projection to the first lattice
becomes an isomorphism after any base change that inverts the parameter; in particular this
identifies the generic fibre over a discrete valuation ring with the Grassmannian.

The coordinate identification scales the basis vectors below the lattice index by the period
parameter. At every transition that does not decrease the lattice index there is an extra factor of
that parameter, which is harmless only because it is a unit. For a strictly increasing sequence of
lattice indices this happens only at the last transition, but the results hold for an arbitrary
sequence. Quotient ranks are used throughout.

In particular the incidence scheme becomes smooth after such a base change
(`TauCeti.AlgebraicGeometry.smooth_pullback_snd_standardChainScheme_hom`).

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, §4.1.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {h r : ℕ} (π : R) (a : Fin (r + 1) → Fin h)

/-- The common generic coordinates of a lattice in the standard chain: the lattice basis
vector with index `k` is sent to `π e_k` for `k < a i`, and to `e_k` otherwise. The unit `u`
is the image of the period parameter in the coefficient algebra. -/
noncomputable def standardChainCoordinates (u : Aˣ) (i : Fin (r + 1)) :
    A ⊗[R] (Fin h → R) ≃ₗ[A] (Fin h → A) :=
  (TensorProduct.piScalarRight R A A (Fin h)).trans
    (LinearEquiv.piCongrRight fun k ↦ LinearEquiv.smulOfUnit (if k < a i then u else 1))

@[simp]
theorem standardChainCoordinates_tmul (u : Aˣ) (i : Fin (r + 1)) (b : A)
    (x : Fin h → R) (k : Fin h) :
    standardChainCoordinates a u i (b ⊗ₜ[R] x) k =
      (if k < a i then (u : A) else 1) * (algebraMap R A (x k) * b) := by
  by_cases hk : k < a i <;> simp [standardChainCoordinates, hk, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, LinearEquiv.smulOfUnit_apply]

/-- The common generic coordinates of a lattice of the chain are the base change of its coordinate
map to `Λ_0`, read in the standard basis. -/
theorem standardChainCoordinates_toLinearMap (u : Aˣ) (hu : algebraMap R A π = u)
    (i : Fin (r + 1)) :
    (standardChainCoordinates a u i).toLinearMap =
      (TensorProduct.piScalarRight R A A (Fin h)).toLinearMap ∘ₗ
        (standardLatticeInclusion R π (a i)).baseChange A := by
  have h : standardLatticeInclusion R π (a i) =
      LinearMap.mulLeft R fun k ↦ if k < a i then π else 1 :=
    LinearMap.ext (standardLatticeInclusion_apply π (a i))
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    piScalarRight_baseChange_mulLeft]
  by_cases hk : k < a i <;> simp [standardChainCoordinates, hk, hu, LinearEquiv.smulOfUnit_apply]

/-- In common coordinates, a transition is the identity if it decreases the lattice index, and
multiplication by the period parameter otherwise. For a strictly increasing `a` only the
periodicity transition is of the second kind. -/
theorem standardChainCoordinates_transition (u : Aˣ) (hu : algebraMap R A π = u)
    (i : Fin (r + 1)) :
    (standardChainCoordinates a u i).toLinearMap ∘ₗ
        (standardChainTransition R π a i).baseChange A =
      (if a i < a (finRotate _ i) then 1 else (u : A)) •
        (standardChainCoordinates a u (finRotate _ i)).toLinearMap := by
  rw [standardChainCoordinates_toLinearMap π a u hu, standardChainCoordinates_toLinearMap π a u hu,
    LinearMap.comp_assoc, ← LinearMap.baseChange_comp,
    standardLatticeInclusion_comp_standardChainTransition, LinearMap.baseChange_smul,
    ← LinearMap.comp_smul]
  split_ifs
  · rw [one_smul, one_smul]
  · rw [← hu, algebraMap_smul]

/-- A transition inclusion becomes inclusion of the submodules in common generic coordinates.
This uses invertibility of the period parameter at the transitions that do not decrease the lattice
index, such as the wraparound step. -/
theorem standardChain_map_le_iff (u : Aˣ)
    (hu : algebraMap R A π = u) (i : Fin (r + 1))
    (N N' : Submodule A (A ⊗[R] (Fin h → R))) :
    N.map ((standardChainTransition R π a i).baseChange A) ≤ N' ↔
      N.map (standardChainCoordinates a u (finRotate _ i)).toLinearMap ≤
        N'.map (standardChainCoordinates a u i).toLinearMap := by
  rw [← Submodule.map_le_map_iff_of_injective (standardChainCoordinates a u i).injective,
    ← Submodule.map_comp, standardChainCoordinates_transition π a u hu]
  have hc : IsUnit (if a i < a (finRotate _ i) then 1 else (u : A)) := by
    split_ifs <;> simp
  rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
  simp only [le_iff_mem_imp_mem, Submodule.mem_comap,
    LinearMap.smul_apply, Submodule.smul_mem_iff_of_isUnit _ hc]

/-- Where the period parameter is invertible, the coordinate map from a standard lattice to `Λ_0`
becomes bijective. -/
theorem baseChange_standardLatticeInclusion_bijective (hπ : IsUnit (algebraMap R A π))
    (j : Fin h) : Function.Bijective ((standardLatticeInclusion R π j).baseChange A) := by
  obtain ⟨u, hu⟩ := hπ
  have hc := congrArg DFunLike.coe
    (standardChainCoordinates_toLinearMap π (fun _ : Fin 1 ↦ j) u hu.symm 0)
  rw [LinearEquiv.coe_toLinearMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap] at hc
  exact (Function.Bijective.of_comp_iff' (LinearEquiv.bijective _) _).mp
    (hc ▸ LinearEquiv.bijective _)

/-- Where the period parameter is invertible, a family of submodules satisfies the standard chain
conditions exactly when all of them have the same image in the base change of `Λ_0`. The quotients
need not be projective. -/
theorem standardChain_compatible_iff_map_standardLatticeInclusion
    (hπ : IsUnit (algebraMap R A π)) (N : Fin (r + 1) → Submodule A (A ⊗[R] (Fin h → R))) :
    (∀ i, (N (finRotate _ i)).map ((standardChainTransition R π a i).baseChange A) ≤ N i) ↔
      ∀ i, (N i).map ((standardLatticeInclusion R π (a i)).baseChange A) =
        (N 0).map ((standardLatticeInclusion R π (a 0)).baseChange A) := by
  obtain ⟨u, hu⟩ := hπ
  simp_rw [standardChain_map_le_iff π a u hu.symm,
    standardChainCoordinates_toLinearMap π a u hu.symm, Submodule.map_comp,
    Submodule.map_le_map_iff_of_injective (LinearEquiv.injective _)]
  let P := fun i ↦ (N i).map ((standardLatticeInclusion R π (a i)).baseChange A)
  constructor
  · intro (hstep : ∀ i, P (finRotate _ i) ≤ P i)
    have hanti : Antitone P := Fin.antitone_iff_succ_le.mpr fun i ↦ by
      have hi : finRotate (r + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simpa only [hi] using hstep i.castSucc
    have hlast : P 0 ≤ P (Fin.last r) := by
      simpa only [finRotate_last] using hstep (Fin.last r)
    exact fun i ↦ le_antisymm (hanti (Fin.zero_le i)) (hlast.trans (hanti (Fin.le_last i)))
  · exact fun hN i ↦ ((hN (finRotate _ i)).trans (hN i).symm).le

/-- A family of Grassmannian points satisfies the standard chain conditions exactly when all its
submodules become one submodule in common generic coordinates, including over nonreduced coefficient
algebras. -/
theorem standardChain_compatible_iff (u : Aˣ)
    (hu : algebraMap R A π = u) {q : ℕ}
    (N : ∀ _ : Fin (r + 1), G(q, A ⊗[R] (Fin h → R); A)) :
    (∀ i, (N (finRotate _ i)).toSubmodule.map
        ((standardChainTransition R π a i).baseChange A) ≤ (N i).toSubmodule) ↔
      ∀ i, (standardChainCoordinates a u i).grassmannianCongr (N i) =
        (standardChainCoordinates a u 0).grassmannianCongr (N 0) := by
  rw [standardChain_compatible_iff_map_standardLatticeInclusion π a (hu ▸ u.isUnit)
    fun i ↦ (N i).toSubmodule]
  refine forall_congr' fun i ↦ ?_
  rw [Module.Grassmannian.ext_iff,
    LinearEquiv.toSubmodule_grassmannianCongr_apply,
    LinearEquiv.toSubmodule_grassmannianCongr_apply,
    standardChainCoordinates_toLinearMap π a u hu,
    standardChainCoordinates_toLinearMap π a u hu, Submodule.map_comp, Submodule.map_comp,
    (Submodule.map_injective_of_injective (LinearEquiv.injective _)).eq_iff]

/-- Over a coefficient algebra in which the period parameter is a unit, compatible standard
chains are equivalent to a single Grassmannian point. The forward map uses common coordinates
at the first lattice; the inverse pulls the same submodule back to every lattice basis. -/
private noncomputable def standardChainFamilyEquiv (u : Aˣ)
    (hu : algebraMap R A π = u) (q : ℕ) :
    {N : ∀ _ : Fin (r + 1), G(q, A ⊗[R] (Fin h → R); A) //
      ∀ i, (N (finRotate _ i)).toSubmodule.map
        ((standardChainTransition R π a i).baseChange A) ≤ (N i).toSubmodule} ≃
      G(q, (Fin h → A); A) where
  toFun N := (standardChainCoordinates a u 0).grassmannianCongr (N.val 0)
  invFun P := ⟨fun i ↦ (standardChainCoordinates a u i).grassmannianCongr.symm P,
    (standardChain_compatible_iff π a u hu _).mpr (by
      intro i
      exact (Equiv.apply_symm_apply _ P).trans (Equiv.apply_symm_apply _ P).symm)⟩
  left_inv N := by
    apply Subtype.ext
    funext i
    apply (standardChainCoordinates a u i).grassmannianCongr.injective
    simpa only [Equiv.apply_symm_apply] using
      ((standardChain_compatible_iff π a u hu N.val).mp N.property i).symm
  right_inv P := Equiv.apply_symm_apply _ P

/-- Affine points of the standard chain incidence scheme, wherever the period parameter is
invertible, are precisely the points of the generic diagonal Grassmannian. -/
noncomputable def standardChainSchemeHomEquiv (u : Aˣ)
    (hu : algebraMap R A π = u) (q : ℕ) :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a) ≃ G(q, A ⊗[R] (Fin h → R); A) :=
  transitionSchemeHomEquiv.trans ((standardChainFamilyEquiv π a u hu q).trans
    (standardChainCoordinates a u 0).grassmannianCongr.symm)

/-- The generic-diagonal equivalence remembers the Grassmannian point at the first lattice. -/
@[simp]
theorem standardChainSchemeHomEquiv_apply (u : Aˣ)
    (hu : algebraMap R A π = u) (q : ℕ)
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a) :
    standardChainSchemeHomEquiv π a u hu q f = (transitionSchemeHomEquiv f).val 0 := by
  exact (standardChainCoordinates a u 0).grassmannianCongr.symm_apply_apply _

/-- The inverse generic-diagonal equivalence transports the chosen submodule to each
lattice basis. This specifies every projection of the reconstructed incidence point. -/
@[simp]
theorem transitionSchemeHomEquiv_standardChainSchemeHomEquiv_symm
    (u : Aˣ) (hu : algebraMap R A π = u) (q : ℕ)
    (P : G(q, A ⊗[R] (Fin h → R); A)) (i : Fin (r + 1)) :
    (transitionSchemeHomEquiv ((standardChainSchemeHomEquiv π a u hu q).symm P)).val i =
      (standardChainCoordinates a u i).grassmannianCongr.symm
        ((standardChainCoordinates a u 0).grassmannianCongr P) := by
  simp [standardChainSchemeHomEquiv, standardChainFamilyEquiv]

/-- The generic-diagonal equivalence commutes with arbitrary changes of coefficient algebra.
The choices of units merely witness invertibility and do not affect the classification. -/
theorem standardChainSchemeHomEquiv_apply_of_comp
    {B : Type u} [CommRing B] [Algebra R B]
    (u : Aˣ) (hu : algebraMap R A π = u) (v : Bˣ) (hv : algebraMap R B π = v)
    (q : ℕ) (φ : A →ₐ[R] B)
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
      standardChainScheme R π q a)
    (hfg : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f.left = g.left) :
    standardChainSchemeHomEquiv π a v hv q g =
      Module.Grassmannian.map φ (standardChainSchemeHomEquiv π a u hu q f) := by
  simp only [standardChainSchemeHomEquiv_apply]
  exact transitionSchemeHomEquiv_apply_of_comp φ f g hfg 0

variable (R) in
/-- The projection of the standard chain incidence scheme to the Grassmannian of its first
lattice, as a morphism over the base. -/
noncomputable def standardChainProjection (q : ℕ) :
    standardChainScheme R π q a ⟶ Over.mk (Module.Grassmannian.toSpec R (Fin h → R) q) :=
  Over.homMk (transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate _) id
    (standardChainTransition R π a) 0) (transitionSchemeπ_toSpec ..)

/-- The underlying scheme morphism of the projection is the projection of the transition scheme
to its first Grassmannian. -/
@[simp]
theorem standardChainProjection_left (q : ℕ) :
    (standardChainProjection R π a q).left =
      transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate _) id
        (standardChainTransition R π a) 0 :=
  (rfl)

/-- Postcomposition with the projection to the first lattice is a bijection on affine points
wherever the period parameter is invertible. -/
theorem comp_standardChainProjection_bijective
    (hπ : IsUnit (algebraMap R A π)) (q : ℕ) :
    Function.Bijective (fun f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a ↦ f ≫
        standardChainProjection R π a q) := by
  obtain ⟨u, hu⟩ := hπ
  let e := standardChainSchemeHomEquiv π a u hu.symm q
  constructor
  · intro f g hfg
    apply e.injective
    apply Module.Grassmannian.toSchemeHom_injective
    simpa only [e, standardChainSchemeHomEquiv_apply,
      toSchemeHom_transitionSchemeHomEquiv_apply, Over.comp_left,
      standardChainProjection_left] using congrArg Over.Hom.left hfg
  · intro g
    let P := (Module.Grassmannian.schemeHomEquiv R (Fin h → R) q A).symm ⟨g.left, Over.w g⟩
    refine ⟨e.symm P, Over.OverMorphism.ext ?_⟩
    simp only [Over.comp_left, standardChainProjection_left]
    rw [← toSchemeHom_transitionSchemeHomEquiv_apply,
      ← standardChainSchemeHomEquiv_apply π a u hu.symm q]
    exact (congrArg Module.Grassmannian.toSchemeHom (e.apply_symm_apply P)).trans
      (Module.Grassmannian.toSchemeHom_schemeHomEquiv_symm_apply _)

/-- The standard chain projection becomes an isomorphism after any base change that makes
the period parameter invertible. In particular its generic fibre over a DVR is the
Grassmannian, with the prescribed projection as its identification. -/
theorem isIso_pullback_map_standardChainProjection
    {K : Type u} [CommRing K] [Algebra R K] (hπ : IsUnit (algebraMap R K π)) (q : ℕ) :
    IsIso ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
      (standardChainProjection R π a q)) := by
  refine Over.Hom.isIso_pullback_map_of_bijective _ fun A _ _ _ _ ↦
    comp_standardChainProjection_bijective π a ?_ q
  rw [IsScalarTower.algebraMap_apply R K A]
  exact hπ.map (algebraMap K A)

/-- The incidence scheme of a standard lattice chain becomes smooth after any base change that makes
the period parameter invertible: it becomes the Grassmannian, or the base for the empty chain. -/
theorem smooth_pullback_snd_standardChainScheme_hom {r : ℕ} (a : Fin r → Fin h)
    {K : Type u} [CommRing K] [Algebra R K] (hπ : IsUnit (algebraMap R K π)) (q : ℕ) :
    Smooth (pullback.snd (standardChainScheme R π q a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := by
  cases r with
  | zero => infer_instance
  | succ r =>
    let e := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
      (standardChainProjection R π a q)
    have : IsIso e := isIso_pullback_map_standardChainProjection π a hπ q
    have he : e.left ≫ pullback.snd (Module.Grassmannian.toSpec R (Fin h → R) q) _ =
        pullback.snd (standardChainScheme R π q a).hom _ := by
      simpa only [Over.pullback_obj_hom, Over.mk_hom] using Over.w e
    rw [← he]
    infer_instance

end TauCeti.AlgebraicGeometry
