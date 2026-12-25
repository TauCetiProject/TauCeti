/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Reconstruction
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic

/-!
# Pointwise Tannakian reconstruction over a noetherian ring

Let `H` be a Hopf algebra over a noetherian commutative ring `k`, flat as a `k`-module, and let
`A` be a commutative `k`-algebra. This file identifies the `A`-valued points of `H` with the
tensor automorphisms of scalar extension on finitely generated `H`-comodules. Over a field every
Hopf algebra is flat, and this is the classical reconstruction of an affine group scheme from its
finite-dimensional representations. Over a noetherian base such as `ℤ` it applies to every flat
affine group scheme, for instance `𝔾_m`, `GL_n` or `μ_n`.

The identification here is for one fixed value algebra `A`; naturality in `A`, and hence the
statement identifying the two functors of points, is in
`TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.GroupFunctor`. Nothing in this file is
stated in terms of affine group schemes: the reconstruction is at the level of the coordinate
Hopf algebra, and passing to `TauCeti.AffineGroupSchemeCat` goes through the anti-equivalence in
`TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence`.

The point reconstructed from a tensor automorphism recovers the automorphism because a tensor
automorphism is determined by its local functionals on the finite subcomodules of the regular
comodule (`TauCeti.Tannaka.localFunctional_injective`). For a finitely generated comodule `M`,
the coaction is a comodule morphism from `M` into the cofree comodule `M ⊗ H`, with the counit as
a linear left inverse. Its image lies in the finitely generated subcomodule spanned by the vectors
`q ⊗ n`, where `n` runs over a finite subcomodule `N` of `H` (one exists over a noetherian base,
by `TauCeti.Subcomodule.exists_finite_subcomodule_of_fg_of_flat`). Each `n ↦ q ⊗ n` is a comodule
morphism out of `N`, and naturality along it computes the automorphism on `q ⊗ n`, read through
the counit, as its local functional at `n` times `q`. No duality is used, so finitely generated
comodules that are not projective, such as torsion ones, are covered.

## Main declarations

* `TauCeti.Tannaka.localFunctional_injective`: a tensor automorphism is determined by its local
  functionals.
* `TauCeti.Tannaka.fgPointTensorIso_reconstructedPoint`: reconstruction is a right inverse to
  the point action.
* `TauCeti.Tannaka.endOfPoint_reconstructedPoint`: a reconstructed point acts through the
  corresponding tensor-automorphism component.
* `TauCeti.Tannaka.fgPointTensorIsoHom_bijective`: the point action is bijective.
* `TauCeti.Tannaka.fgPointTensorIsoEquiv`: the Tannakian equivalence, for a fixed value algebra,
  between algebra-valued points and tensor automorphisms of finite-comodule scalar extension.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5, for comodules over a flat Hopf algebra over a noetherian ring.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
* `Mathlib/RepresentationTheory/Tannaka.lean`: the final `MulEquiv.ofBijective` packaging follows
  the finite-group Tannaka theorem there.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.Tannaka

universe u

section Determination

variable {k H : Type u} [CommRing k] [Semiring H] [Bialgebra k H] [Module.Flat k H]

-- The cofree coaction on `M ⊗[k] H` is the only comodule structure used on such a tensor product
-- in this section. It is local because a module can carry many coactions.
attribute [local instance] Comodule.cofree

/-- The comodule morphism `n ↦ q ⊗ n` from a subcomodule of the regular comodule into the cofree
comodule on `M`. -/
private noncomputable def tmulHom {M : Type u} [AddCommMonoid M] [Module k M]
    (N : Subcomodule k H H) (q : M) : Comodule.Hom k H N (M ⊗[k] H) :=
  Comodule.Hom.cofreeLift (C := H)
    (((Coalgebra.counit (R := k) (A := H)).comp (SMulMemClass.subtype N)).smulRight q)

private theorem tmulHom_apply {M : Type u} [AddCommMonoid M] [Module k M]
    (N : Subcomodule k H H) (q : M) (n : N) : tmulHom N q n = q ⊗ₜ[k] (n : H) := by
  simp [tmulHom, Comodule.Hom.cofreeLift_apply, ← LinearMap.toSpanSingleton_comp,
    LinearMap.rTensor_comp_apply, Comodule.instSelf_coact, Coalgebra.rTensor_counit_comul]

omit [Module.Flat k H] in
/-- Scalar extension of `n ↦ ε(n) q` is counit evaluation followed by `a ↦ a ⊗ q`. -/
private theorem baseChange_smulRight_counit (A : Type u) [CommSemiring A] [Algebra k A]
    {M : Type u} [AddCommMonoid M] [Module k M] (N : Subcomodule k H H) (q : M)
    (z : A ⊗[k] N) :
    (((Coalgebra.counit (R := k) (A := H)).comp (SMulMemClass.subtype N)).smulRight q).baseChange
        A z = counitEvaluation k H A N z • ((1 : A) ⊗ₜ[k] q) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
  | tmul a n =>
    simp [counitEvaluation_tmul, TensorProduct.smul_tmul', Algebra.smul_def, Algebra.commutes]

omit [Module.Flat k H] in
/-- The component of a tensor automorphism on `M` is determined by its component on `K` when
`M` maps to `K` by a comodule morphism with a linear left inverse `E`, read after `E`. -/
private theorem scalarExtensionComponent_eq_of_leftInverse (A : Type u) [CommSemiring A]
    [Algebra k A] (η θ : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))
    {M K : FGComoduleCat.{u, u, u} k H} (c : M ⟶ K) (E : K →ₗ[k] M)
    (hEc : E ∘ₗ c.hom.toLinearMap = LinearMap.id)
    (hK : E.baseChange A ∘ₗ scalarExtensionComponent k H A η K =
      E.baseChange A ∘ₗ scalarExtensionComponent k H A θ K) :
    scalarExtensionComponent k H A η M = scalarExtensionComponent k H A θ M := by
  have key (ζ : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A)) :
      scalarExtensionComponent k H A ζ M =
        (E.baseChange A ∘ₗ scalarExtensionComponent k H A ζ K) ∘ₗ
          c.hom.toLinearMap.baseChange A := by
    rw [LinearMap.comp_assoc, ← scalarExtensionComponent_natural, ← LinearMap.comp_assoc,
      ← LinearMap.baseChange_comp, hEc, LinearMap.baseChange_id, LinearMap.id_comp]
  rw [key η, key θ, hK]

/-- Read through the counit of the cofree comodule, the component of a tensor automorphism on a
subcomodule `K` of `M ⊗ H` sends `1 ⊗ (q ⊗ n)` to the local functional at `n` times `1 ⊗ q`. -/
private theorem cofreeCounit_scalarExtensionComponent_tmulHom (A : Type u) [CommSemiring A]
    [Algebra k A] (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))
    {M : Type u} [AddCommMonoid M] [Module k M]
    (N : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H))
    (K : Subcomodule k H (M ⊗[k] H)) [Module.Finite k K] (q : M)
    (hq : ∀ n, tmulHom N.val q n ∈ K) (n : N.val) :
    ((Comodule.cofreeCounit k H M ∘ₗ SMulMemClass.subtype K).baseChange A)
        (scalarExtensionComponent k H A η (FGComoduleCat.of (R := k) (C := H) K)
          ((1 : A) ⊗ₜ[k] ⟨tmulHom N.val q n, hq n⟩)) =
      localFunctional k H A η N n • ((1 : A) ⊗ₜ[k] q) := by
  let _ : Module.Finite k N.val := Subcomodule.mem_finiteSubcomodules.mp N.property
  let ι : finiteRegularObject k H N ⟶ FGComoduleCat.of (R := k) (C := H) K :=
    FGComoduleCat.ofHom (R := k) (C := H) ((tmulHom N.val q).codRestrict K hq)
  have hι_apply (n : N.val) : (ι.hom.toLinearMap n : M ⊗[k] H) = tmulHom N.val q n := by
    -- `ι` is `FGComoduleCat.ofHom` of the corestriction; its domain is `finiteRegularObject`,
    -- not syntactically `FGComoduleCat.of`, so the `ofHom` lemmas do not rewrite here.
    change ((tmulHom N.val q).codRestrict K hq n : M ⊗[k] H) = _
    rw [Comodule.Hom.codRestrict_apply]
  have hι : (Comodule.cofreeCounit k H M ∘ₗ SMulMemClass.subtype K) ∘ₗ ι.hom.toLinearMap =
      ((Coalgebra.counit (R := k) (A := H)).comp (SMulMemClass.subtype N.val)).smulRight q := by
    ext n
    rw [LinearMap.comp_apply, LinearMap.comp_apply, SMulMemClass.subtype_apply, hι_apply]
    exact LinearMap.congr_fun (Comodule.Hom.cofreeCounit_comp_cofreeLift _) n
  have h1 : ((1 : A) ⊗ₜ[k] (⟨tmulHom N.val q n, hq n⟩ : K)) =
      ι.hom.toLinearMap.baseChange A ((1 : A) ⊗ₜ[k] n) := by
    rw [LinearMap.baseChange_tmul]
    exact congrArg _ (Subtype.ext (hι_apply n).symm)
  have hnat := LinearMap.congr_fun (scalarExtensionComponent_natural k H A η ι) ((1 : A) ⊗ₜ[k] n)
  have hιA := LinearMap.congr_fun (congrArg (LinearMap.baseChange A) hι)
    (scalarExtensionComponent k H A η (finiteRegularObject k H N) ((1 : A) ⊗ₜ[k] n))
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at hιA
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hnat
  rw [h1, ← hnat, hιA, baseChange_smulRight_counit, localFunctional_apply]

/-- The subcomodule of the cofree comodule `M ⊗ H` spanned by the vectors `q ⊗ n` with `n` in a
subcomodule `N` of the regular comodule. -/
private noncomputable def tmulSpan (M : Type u) [AddCommMonoid M] [Module k M]
    (N : Subcomodule k H H) : Subcomodule k H (M ⊗[k] H) :=
  ⨆ q : M, Comodule.Hom.range (tmulHom N q)

private theorem mem_tmulSpan_iff {M : Type u} [AddCommMonoid M] [Module k M]
    {N : Subcomodule k H H} {y : M ⊗[k] H} :
    y ∈ tmulSpan M N ↔ y ∈ ⨆ q : M, LinearMap.range (tmulHom N q).toLinearMap := by
  rw [tmulSpan, ← Subcomodule.mem_toSubmodule, Subcomodule.iSup_toSubmodule]
  simp only [Comodule.Hom.range_toSubmodule]

private theorem tmulHom_mem_tmulSpan {M : Type u} [AddCommMonoid M] [Module k M]
    (N : Subcomodule k H H) (q : M) (n : N) : tmulHom N q n ∈ tmulSpan M N :=
  mem_tmulSpan_iff.mpr (Submodule.mem_iSup_of_mem q ⟨n, rfl⟩)

/-- Two linear maps out of `tmulSpan M N` agree once they agree on the spanning vectors `q ⊗ n`. -/
private theorem tmulSpan_linearMap_ext {M : Type u} [AddCommMonoid M] [Module k M]
    {N : Subcomodule k H H} {P : Type*} [AddCommMonoid P] [Module k P]
    {f g : tmulSpan M N →ₗ[k] P}
    (h : ∀ q n, f ⟨tmulHom N q n, tmulHom_mem_tmulSpan N q n⟩ =
      g ⟨tmulHom N q n, tmulHom_mem_tmulSpan N q n⟩) : f = g := by
  ext x
  have hle : ⨆ q : M, LinearMap.range (tmulHom N q).toLinearMap ≤
      (LinearMap.eqLocus f g).map (SMulMemClass.subtype (tmulSpan M N)) :=
    iSup_le fun q ↦ by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨tmulHom N q n, tmulHom_mem_tmulSpan N q n⟩, h q n, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle (mem_tmulSpan_iff.mp x.property)
  rwa [← Subtype.ext hyx]

/-- Over a noetherian ring, a finitely generated comodule `M` has a finite subcomodule `N` of the
regular comodule such that `tmulSpan M N` is finitely generated and contains the coaction of
every vector of `M`. -/
private theorem exists_tmulSpan [IsNoetherianRing k] (M : Type u) [AddCommMonoid M]
    [Module k M] [Comodule k H M] [Module.Finite k M] :
    ∃ N : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H),
      Module.Finite k (tmulSpan M N.val) ∧
        ∀ m : M, Comodule.coact (R := k) (C := H) (M := M) m ∈ tmulSpan M N.val := by
  obtain ⟨N, hN, hcoact⟩ :=
    Subcomodule.exists_finite_coact_mem_range_lTensor (R := k) (C := H) (M := M)
  refine ⟨⟨N, Subcomodule.mem_finiteSubcomodules.mpr hN⟩, ?_, fun m ↦ ?_⟩
  · have hle : (tmulSpan M N).toSubmodule ≤ LinearMap.range (N.toSubmodule.subtype.lTensor M) := by
      intro y hy
      refine IsMemLE.le_iff_mem_imp_mem.mp (iSup_le fun q ↦ ?_) (mem_tmulSpan_iff.mp hy)
      rintro _ ⟨n, rfl⟩
      refine ⟨q ⊗ₜ[k] ⟨n.val, n.property⟩, ?_⟩
      rw [LinearMap.lTensor_tmul]
      exact (tmulHom_apply N q n).symm
    -- Submodules of finite modules are finite over a noetherian ring once `M ⊗ H` is seen as an
    -- additive group, which its module structure over the ring `k` allows.
    let : AddCommGroup (M ⊗[k] H) := Module.addCommMonoidToAddCommGroup k
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)
  · obtain ⟨y, hy⟩ := hcoact m
    rw [← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul q n =>
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
      exact tmulHom_apply N q n ▸ tmulHom_mem_tmulSpan N q n
    | add x y hx hy => simpa only [map_add] using add_mem hx hy

/-- Two tensor automorphisms with the same local functional on `N` agree on `tmulSpan M N`, read
through the counit of the cofree comodule. -/
private theorem cofreeCounit_comp_scalarExtensionComponent_tmulSpan (A : Type u)
    [CommSemiring A] [Algebra k A] {η θ : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A)}
    {M : Type u} [AddCommMonoid M] [Module k M]
    (N : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H))
    (h : localFunctional k H A η N = localFunctional k H A θ N)
    [Module.Finite k (tmulSpan M N.val)] :
    (Comodule.cofreeCounit k H M ∘ₗ SMulMemClass.subtype (tmulSpan M N.val)).baseChange A ∘ₗ
        scalarExtensionComponent k H A η (FGComoduleCat.of (R := k) (C := H) (tmulSpan M N.val)) =
      (Comodule.cofreeCounit k H M ∘ₗ SMulMemClass.subtype (tmulSpan M N.val)).baseChange A ∘ₗ
        scalarExtensionComponent k H A θ
          (FGComoduleCat.of (R := k) (C := H) (tmulSpan M N.val)) := by
  apply (LinearMap.liftBaseChangeEquiv A).symm.injective
  -- On the spanning vectors `q ⊗ n` both sides are local functionals.
  refine tmulSpan_linearMap_ext fun q n ↦ ?_
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply]
  exact (cofreeCounit_scalarExtensionComponent_tmulHom A η N _ q
    (tmulHom_mem_tmulSpan N.val q) n).trans
      ((congrArg (· • ((1 : A) ⊗ₜ[k] q)) (LinearMap.congr_fun h n)).trans
        (cofreeCounit_scalarExtensionComponent_tmulHom A θ N _ q
          (tmulHom_mem_tmulSpan N.val q) n).symm)

/-- **A tensor automorphism is determined by its local functionals.** Over a noetherian ring and
for a flat bialgebra `H`, two tensor automorphisms of scalar extension on finitely generated
`H`-comodules are equal when their functionals on all finite subcomodules of the regular comodule
are equal. -/
theorem localFunctional_injective [IsNoetherianRing k] (A : Type u) [CommSemiring A]
    [Algebra k A] : Function.Injective (localFunctional k H A) := by
  intro η θ h
  apply scalarExtensionComponent_ext
  intro M
  obtain ⟨N, hfin, hcoact⟩ := exists_tmulSpan (k := k) (H := H) M
  -- The coaction maps `M` into `tmulSpan M N`, with the counit of `M ⊗ H` as left inverse.
  let c : M ⟶ FGComoduleCat.of (R := k) (C := H) (tmulSpan M N.val) :=
    FGComoduleCat.ofHom (R := k) (C := H)
      ((Comodule.Hom.cofreeUnit (C := H) M).codRestrict (tmulSpan M N.val) hcoact)
  have hc_apply (m : M) :
      SMulMemClass.subtype (tmulSpan M N.val) (c.hom.toLinearMap m) = Comodule.coact m := by
    -- `c` is `FGComoduleCat.ofHom` of the corestricted coaction; as for `ι` above, its domain
    -- `M` is not syntactically `FGComoduleCat.of`, so the `ofHom` lemmas do not rewrite here.
    change ((Comodule.Hom.cofreeUnit (C := H) M).codRestrict (tmulSpan M N.val) hcoact m :
      M ⊗[k] H) = _
    exact (Comodule.Hom.codRestrict_apply _ _ hcoact m).trans (Comodule.Hom.cofreeUnit_apply m)
  refine scalarExtensionComponent_eq_of_leftInverse A η θ c
    (Comodule.cofreeCounit k H M ∘ₗ SMulMemClass.subtype (tmulSpan M N.val)) ?_
    (cofreeCounit_comp_scalarExtensionComponent_tmulSpan A N (congrFun h N))
  ext m
  simp only [LinearMap.comp_apply, hc_apply, Comodule.cofreeCounit_def, LinearEquiv.coe_toLinearMap,
    Comodule.rid_lTensor_counit_coact, LinearMap.id_apply]

end Determination

section Reconstruction

variable (k H A : Type u) [CommRing k] [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H]
  [Module.Flat k H] [CommSemiring A] [Algebra k A]

/-- The tensor automorphism induced by a reconstructed point is the original tensor
automorphism. Thus reconstruction is a right inverse to the tensor action of points. -/
@[simp]
theorem fgPointTensorIso_reconstructedPoint
    (eta : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A)) :
    fgPointTensorIso k H A (reconstructedPoint k H A eta) = eta := by
  refine localFunctional_injective A (funext fun N ↦ LinearMap.ext fun n ↦ ?_)
  rw [localFunctional_fgPointTensorIso, reconstructedPoint_apply, globalFunctional_apply]

/-- The action of a point reconstructed from a tensor automorphism is that automorphism's
component on every finitely generated comodule. -/
@[simp]
theorem endOfPoint_reconstructedPoint
    (eta : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))
    (M : FGComoduleCat.{u, u, u} k H) :
    Comodule.endOfPoint M (reconstructedPoint k H A eta).ofConv =
      scalarExtensionComponent k H A eta M := by
  rw [← Comodule.pointsAction_toLinearMap,
    ← scalarExtensionComponent_fgPointTensorIso,
    fgPointTensorIso_reconstructedPoint]

/-- **Tannakian reconstruction of points over a noetherian ring.** For a flat Hopf algebra `H`
over a noetherian ring `k` and a commutative `k`-algebra `A`, sending an `A`-point of `H` to its
action on scalar extensions is a bijection onto the tensor automorphisms of scalar extension to
`A` on finitely generated `H`-comodules. -/
theorem fgPointTensorIsoHom_bijective : Function.Bijective (fgPointTensorIsoHom k H A) :=
  ⟨Function.LeftInverse.injective (reconstructedPoint_fgPointTensorIso k H A),
    Function.RightInverse.surjective (fgPointTensorIso_reconstructedPoint k H A)⟩

/-- Algebra-valued points of a flat Hopf algebra over a noetherian ring are equivalent to tensor
automorphisms of scalar extension on its finitely generated comodules. -/
noncomputable def fgPointTensorIsoEquiv :
    WithConv (H →ₐ[k] A) ≃*
      Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A) :=
  MulEquiv.ofBijective (fgPointTensorIsoHom k H A) (fgPointTensorIsoHom_bijective k H A)

/-- The Tannakian equivalence sends a point to its tensor action. -/
@[simp]
theorem fgPointTensorIsoEquiv_apply (g : WithConv (H →ₐ[k] A)) :
    fgPointTensorIsoEquiv k H A g = fgPointTensorIso k H A g :=
  (rfl)

/-- The inverse Tannakian equivalence reconstructs the point of a tensor automorphism. -/
@[simp]
theorem fgPointTensorIsoEquiv_symm_apply
    (eta : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A)) :
    (fgPointTensorIsoEquiv k H A).symm eta = reconstructedPoint k H A eta := by
  apply (fgPointTensorIsoEquiv k H A).injective
  rw [MulEquiv.apply_symm_apply, fgPointTensorIsoEquiv_apply,
    fgPointTensorIso_reconstructedPoint]

end Reconstruction

end TauCeti.Tannaka
