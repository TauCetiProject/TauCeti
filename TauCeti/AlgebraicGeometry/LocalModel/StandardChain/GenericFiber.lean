/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Order.Fin.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic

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
parameter. At the last transition there is an extra factor of that parameter, which is harmless
only because it is a unit. Quotient ranks are used throughout.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, §4.1.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry TensorProduct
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
    TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, LinearEquiv.smulOfUnit,
    DistribMulAction.toLinearEquiv, DistribMulAction.toAddEquiv, Units.smul_def]

/-- In common coordinates, every transition is the identity, except for the periodicity
transition, which is multiplication by the period parameter. -/
theorem standardChainCoordinates_transition (ha : StrictMono a) (u : Aˣ)
    (hu : algebraMap R A π = u) (i : Fin (r + 1)) :
    (standardChainCoordinates a u i).toLinearMap ∘ₗ
        (standardChainTransition R π a i).baseChange A =
      (if i = Fin.last r then (u : A) else 1) •
        (standardChainCoordinates a u (finRotate _ i)).toLinearMap := by
  apply AlgebraTensorModule.ext
  intro b x
  ext k
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    standardChainCoordinates_tmul, standardChainTransition_apply, map_mul,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = Fin.last r
  · subst i
    rw [finRotate_last]
    have hk := mem_standardChainStep_last (k := k) ha.monotone
    have hle := ha.monotone (Fin.zero_le (Fin.last r))
    by_cases hm : k ∈ standardChainStep a (Fin.last r)
    · rw [standardChainDiag_of_mem π hm, hu]
      grind
    · rw [standardChainDiag_of_notMem π hm, map_one]
      grind
  · have hk := mem_standardChainStep_of_ne_last (k := k) ha hi
    have hlt := ha ((lt_finRotate_iff_ne_last i).2 hi)
    by_cases hm : k ∈ standardChainStep a i
    · rw [standardChainDiag_of_mem π hm, hu]
      grind
    · rw [standardChainDiag_of_notMem π hm, map_one]
      grind

/-- A transition inclusion becomes inclusion of the submodules in common generic coordinates.
This uses invertibility of the period parameter at the wraparound step. -/
theorem standardChain_map_le_iff (ha : StrictMono a) (u : Aˣ)
    (hu : algebraMap R A π = u) (i : Fin (r + 1))
    (N N' : Submodule A (A ⊗[R] (Fin h → R))) :
    N.map ((standardChainTransition R π a i).baseChange A) ≤ N' ↔
      N.map (standardChainCoordinates a u (finRotate _ i)).toLinearMap ≤
        N'.map (standardChainCoordinates a u i).toLinearMap := by
  rw [← Submodule.map_le_map_iff_of_injective (standardChainCoordinates a u i).injective,
    ← Submodule.map_comp, standardChainCoordinates_transition π a ha u hu]
  have hc : IsUnit (if i = Fin.last r then (u : A) else 1) := by
    split_ifs <;> simp
  rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
  simp only [le_iff_mem_imp_mem, Submodule.mem_comap,
    LinearMap.smul_apply, Submodule.smul_mem_iff_of_isUnit _ hc]

/-- A family satisfies the standard chain conditions exactly when all its submodules become
one submodule in common generic coordinates, including over nonreduced coefficient algebras. -/
theorem standardChain_compatible_iff (ha : StrictMono a) (u : Aˣ)
    (hu : algebraMap R A π = u) {q : ℕ}
    (N : ∀ _ : Fin (r + 1), G(q, A ⊗[R] (Fin h → R); A)) :
    (∀ i, (N (finRotate _ i)).toSubmodule.map
        ((standardChainTransition R π a i).baseChange A) ≤ (N i).toSubmodule) ↔
      ∀ i, (standardChainCoordinates a u i).grassmannianCongr (N i) =
        (standardChainCoordinates a u 0).grassmannianCongr (N 0) := by
  simp_rw [standardChain_map_le_iff π a ha u hu]
  let P := fun i ↦ ((standardChainCoordinates a u i).grassmannianCongr (N i)).toSubmodule
  constructor
  · intro hN
    have hstep : ∀ i, P (finRotate _ i) ≤ P i := by
      simpa only [P, LinearEquiv.toSubmodule_grassmannianCongr_apply] using hN
    have hanti : Antitone P := Fin.antitone_iff_succ_le.mpr fun i ↦ by
      have hi : finRotate (r + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simpa only [hi] using hstep i.castSucc
    have hlast : P 0 ≤ P (Fin.last r) := by
      simpa only [finRotate_last] using hstep (Fin.last r)
    intro i
    exact Module.Grassmannian.ext (le_antisymm (hanti (Fin.zero_le i))
      (hlast.trans (hanti (Fin.le_last i))))
  · intro hN i
    have hEq : P (finRotate _ i) = P i := congrArg Module.Grassmannian.toSubmodule
      ((hN (finRotate _ i)).trans (hN i).symm)
    simpa only [P, LinearEquiv.toSubmodule_grassmannianCongr_apply] using hEq.le

/-- Over a coefficient algebra in which the period parameter is a unit, compatible standard
chains are equivalent to a single Grassmannian point. The forward map uses common coordinates
at the first lattice; the inverse pulls the same submodule back to every lattice basis. -/
private noncomputable def standardChainFamilyEquiv (ha : StrictMono a) (u : Aˣ)
    (hu : algebraMap R A π = u) (q : ℕ) :
    {N : ∀ _ : Fin (r + 1), G(q, A ⊗[R] (Fin h → R); A) //
      ∀ i, (N (finRotate _ i)).toSubmodule.map
        ((standardChainTransition R π a i).baseChange A) ≤ (N i).toSubmodule} ≃
      G(q, (Fin h → A); A) where
  toFun N := (standardChainCoordinates a u 0).grassmannianCongr (N.val 0)
  invFun P := ⟨fun i ↦ (standardChainCoordinates a u i).grassmannianCongr.symm P,
    (standardChain_compatible_iff π a ha u hu _).mpr (by
      intro i
      exact (Equiv.apply_symm_apply _ P).trans (Equiv.apply_symm_apply _ P).symm)⟩
  left_inv N := by
    apply Subtype.ext
    funext i
    apply (standardChainCoordinates a u i).grassmannianCongr.injective
    simpa only [Equiv.apply_symm_apply] using
      ((standardChain_compatible_iff π a ha u hu N.val).mp N.property i).symm
  right_inv P := Equiv.apply_symm_apply _ P

/-- Affine points of the standard chain incidence scheme, wherever the period parameter is
invertible, are precisely the points of the generic diagonal Grassmannian. -/
noncomputable def standardChainSchemeHomEquiv (ha : StrictMono a) (u : Aˣ)
    (hu : algebraMap R A π = u) (q : ℕ) :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a) ≃ G(q, A ⊗[R] (Fin h → R); A) :=
  transitionSchemeHomEquiv.trans ((standardChainFamilyEquiv π a ha u hu q).trans
    (standardChainCoordinates a u 0).grassmannianCongr.symm)

/-- The generic-diagonal equivalence remembers the Grassmannian point at the first lattice. -/
@[simp]
theorem standardChainSchemeHomEquiv_apply (ha : StrictMono a) (u : Aˣ)
    (hu : algebraMap R A π = u) (q : ℕ)
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a) :
    standardChainSchemeHomEquiv π a ha u hu q f = (transitionSchemeHomEquiv f).val 0 := by
  exact (standardChainCoordinates a u 0).grassmannianCongr.symm_apply_apply _

/-- The inverse generic-diagonal equivalence transports the chosen submodule to each
lattice basis. This specifies every projection of the reconstructed incidence point. -/
@[simp]
theorem transitionSchemeHomEquiv_standardChainSchemeHomEquiv_symm
    (ha : StrictMono a) (u : Aˣ) (hu : algebraMap R A π = u) (q : ℕ)
    (P : G(q, A ⊗[R] (Fin h → R); A)) (i : Fin (r + 1)) :
    (transitionSchemeHomEquiv ((standardChainSchemeHomEquiv π a ha u hu q).symm P)).val i =
      (standardChainCoordinates a u i).grassmannianCongr.symm
        ((standardChainCoordinates a u 0).grassmannianCongr P) := by
  simp only [standardChainSchemeHomEquiv, Equiv.symm_trans, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.symm_symm, standardChainFamilyEquiv]
  rfl

/-- The generic-diagonal equivalence commutes with arbitrary changes of coefficient algebra.
The choices of units merely witness invertibility and do not affect the classification. -/
theorem standardChainSchemeHomEquiv_apply_of_comp
    {B : Type u} [CommRing B] [Algebra R B] (ha : StrictMono a)
    (u : Aˣ) (hu : algebraMap R A π = u) (v : Bˣ) (hv : algebraMap R B π = v)
    (q : ℕ) (φ : A →ₐ[R] B)
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
      standardChainScheme R π q a)
    (hfg : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f.left = g.left) :
    standardChainSchemeHomEquiv π a ha v hv q g =
      Module.Grassmannian.map φ (standardChainSchemeHomEquiv π a ha u hu q f) := by
  simp only [standardChainSchemeHomEquiv_apply]
  exact transitionSchemeHomEquiv_apply_of_comp φ f g hfg 0

/-- Projection to the first lattice induces a bijection on affine points wherever the period
parameter is invertible. -/
theorem standardChainProjection_bijective (ha : StrictMono a)
    (hπ : IsUnit (algebraMap R A π)) (q : ℕ) :
    Function.Bijective (fun f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardChainScheme R π q a ↦ f ≫
        Over.homMk (V := Over.mk (Module.Grassmannian.toSpec R (Fin h → R) q))
          (transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate _) id
          (standardChainTransition R π a) 0) (transitionSchemeπ_toSpec ..)) := by
  obtain ⟨u, hu⟩ := hπ
  let e := standardChainSchemeHomEquiv π a ha u hu.symm q
  constructor
  · intro f g hfg
    apply e.injective
    apply Module.Grassmannian.toSchemeHom_injective
    simpa only [e, standardChainSchemeHomEquiv_apply,
      toSchemeHom_transitionSchemeHomEquiv_apply, Over.comp_left,
      Over.homMk_left] using congrArg Over.Hom.left hfg
  · intro g
    let P := (Module.Grassmannian.schemeHomEquiv R (Fin h → R) q A).symm ⟨g.left, Over.w g⟩
    refine ⟨e.symm P, Over.OverMorphism.ext ?_⟩
    simp only [Over.comp_left, Over.homMk_left]
    rw [← toSchemeHom_transitionSchemeHomEquiv_apply,
      ← standardChainSchemeHomEquiv_apply π a ha u hu.symm q]
    exact (congrArg Module.Grassmannian.toSchemeHom (e.apply_symm_apply P)).trans
      (Module.Grassmannian.toSchemeHom_schemeHomEquiv_symm_apply _)

private theorem standardChainProjection_pullback_bijective (ha : StrictMono a)
    {K : Type u} [CommRing K] [Algebra R K] (hπ : IsUnit (algebraMap R A π)) (q : ℕ)
    (S : Over (Spec (.of K)))
    (eS : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj S ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    Function.Bijective (fun f : S ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj
        (standardChainScheme R π q a) ↦ f ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
        (Over.homMk (V := Over.mk (Module.Grassmannian.toSpec R (Fin h → R) q))
          (transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate _) id
            (standardChainTransition R π a) 0) (transitionSchemeπ_toSpec ..))) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let p := Over.homMk (V := Over.mk (Module.Grassmannian.toSpec R (Fin h → R) q))
    (transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate _) id
      (standardChainTransition R π a) 0) (transitionSchemeπ_toSpec ..)
  let e (Z : Over (Spec (.of R))) :=
    ((Over.mapPullbackAdj b).homEquiv S Z).symm.trans (Iso.homCongr eS (Iso.refl Z))
  have hbij := standardChainProjection_bijective π a ha hπ q
  have he (f : S ⟶ (Over.pullback b).obj (standardChainScheme R π q a)) :
      e _ (f ≫ (Over.pullback b).map p) = e _ f ≫ p := by
    simp [e, Iso.homCongr, (Over.mapPullbackAdj b).homEquiv_naturality_right_symm,
      Category.assoc]
  constructor
  · intro f g hfg
    apply (e _).injective
    apply hbij.injective
    exact (he f).symm.trans ((congrArg (e _) hfg).trans (he g))
  · intro g
    obtain ⟨f, hf⟩ := hbij.surjective (e _ g)
    refine ⟨(e _).symm f, (e _).injective ?_⟩
    exact (he _).trans ((congrArg (fun t ↦ t ≫ p) ((e _).apply_symm_apply f)).trans hf)

/-- The standard chain projection becomes an isomorphism after any base change that makes
the period parameter invertible. In particular its generic fibre over a DVR is the
Grassmannian, with the prescribed projection as its identification. -/
theorem isIso_standardChainProjection_pullback (ha : StrictMono a)
    {K : Type u} [CommRing K] [Algebra R K] (hπ : IsUnit (algebraMap R K π)) (q : ℕ) :
    IsIso ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
      (Over.homMk (V := Over.mk (Module.Grassmannian.toSpec R (Fin h → R) q))
        (transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate _) id
          (standardChainTransition R π a) 0) (transitionSchemeπ_toSpec ..))) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let p := Over.homMk (V := Over.mk (Module.Grassmannian.toSpec R (Fin h → R) q))
    (transitionSchemeπ R (Fin h → R) (fun _ ↦ q) (finRotate _) id
      (standardChainTransition R π a) 0) (transitionSchemeπ_toSpec ..)
  suffices hmap : IsIso ((TauCeti.CommAlgCat.pointsFunctor K).map
      ((Over.pullback b).map p)) by
    let := hmap
    exact isIso_of_reflects_iso _ (TauCeti.CommAlgCat.pointsFunctor K)
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro B
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let A := B.unop.unop
  let : Algebra R A := Algebra.compHom A (algebraMap R K)
  let : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq' rfl
  let eS : (Over.map b).obj ((algSpec (CommRingCat.of K)).obj B.unop) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    Over.isoMk (Iso.refl _) (by
      simp only [Iso.refl_hom, Over.map_obj_left,
        Over.mk_hom, Over.map_obj_hom, algSpec_obj_hom]
      exact Spec.map_comp (CommRingCat.ofHom (algebraMap R K))
        (CommRingCat.ofHom (algebraMap K A)))
  have hb : IsUnit (algebraMap R A π) := by
    rw [IsScalarTower.algebraMap_apply R K A]
    exact hπ.map (algebraMap K A)
  exact standardChainProjection_pullback_bijective π a ha hb q _ eS

end TauCeti.AlgebraicGeometry
