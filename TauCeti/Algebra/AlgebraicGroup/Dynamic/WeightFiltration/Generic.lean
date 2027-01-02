/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Tower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Tower
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The weight filtration of a conjugate cocharacter at a generic point

Let `G = Spec H` be an affine group over `E`, let `l` be a cocharacter of `G` over a field `F`, and
let `V` be a representation of `G`. Let `g` be a point of `G` with values in an `F`-algebra `K`
which is *generic* over `F`: no nonzero function on `G_F` vanishes at `g`, that is, the homomorphism
`F ⊗[E] H → K` is injective. An example is the universal point, with `K = F ⊗[E] H`.

If a vector `x` over `F` lies in step `i` of the filtration by the weights of the conjugate of `l`
by `g`, then `g⁻¹ x` lies in step `i` of the filtration for `l`. As `g` is generic, this holds for
all translates of `x`. This file proves this for vectors of `L ⊗[E] V`, where `F / L / E` is a
tower. If `L` has an automorphism `σ` with fixed field `E`, and `x` is an eigenvector of the
semilinear map `b ∘ (σ ⊗ id)` of a point `b ∈ G(L)`, then the translates of `x` span a
subrepresentation over `E`, on which step `i` of the filtration for `l` is everything.

## Main results

* `BialgHom.one_tmul_convolutionAction_mem_towerWeightFiltration`: the translates of a vector in
  step `i` of the filtration at a generic point lie in step `i` of the filtration for `l`.
* `BialgHom.exists_subcomodule_towerWeightFiltration_eq_top`: an eigenvector in step `i` of the
  filtration at a generic point lies in a subrepresentation on which step `i` is everything.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
-/

public section

open TauCeti WithConv
open scoped TensorProduct

attribute [local instance] Comodule.baseChange

namespace BialgHom

/-- **Translates at a generic point.** Let `l` be a cocharacter over `F`, and let `g` be a point of
`G` over `K` which is generic over `F`. If `1 ⊗ x` lies in step `i` of the filtration defined by the
conjugate of `l` by `g`, then for every functional `q` on the coordinate ring of `G` the vector
`1 ⊗ q x` lies in step `i` of the filtration defined by `l`. -/
theorem one_tmul_convolutionAction_mem_towerWeightFiltration {E L F K H V : Type*} [CommRing E]
    [CommSemiring L] [Algebra E L] [Field F] [Algebra E F] [Algebra L F] [IsScalarTower E L F]
    [CommRing K] [Algebra E K] [Algebra L K] [IsScalarTower E L K] [Algebra F K]
    [IsScalarTower E F K] [IsScalarTower L F K] [CommRing H] [HopfAlgebra E H] [AddCommGroup V]
    [Module E V] [Comodule E H V] (l : F ⊗[E] H →ₐc[F] LaurentPolynomial F)
    {g : WithConv (H →ₐ[E] K)}
    (hg : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g).ofConv) {x : L ⊗[E] V}
    {i : ℤ} (hx : 1 ⊗ₜ x ∈ (((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E F H K).symm.toBialgHom).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv g)).towerWeightFiltration L V i)
    (q : WithConv (H →ₗ[E] E)) :
    1 ⊗ₜ (Comodule.convolutionAction (M := V) q).baseChange L x ∈
      l.towerWeightFiltration L V i := by
  have hg' : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g⁻¹).ofConv := by
    convert hg.comp (HopfAlgebra.antipodeAlgEquiv (R := F)).injective using 1
    ext y
    rw [map_inv, WithConv.algHom_inv_apply, Function.comp_apply, HopfAlgebra.antipodeAlgEquiv_apply]
  let φ := (IsScalarTower.toAlgHom E L F).toLinearMap.rTensor V
  have hφ : TensorProduct.AlgebraTensorModule.cancelBaseChange E F K K V (1 ⊗ₜ φ x) =
      (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V x := by
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul,
      ← LinearMap.rTensor_comp_apply]
    congr 2
    ext a
    simp [← IsScalarTower.algebraMap_apply L F K]
  rw [one_tmul_mem_towerWeightFiltration, ← hφ,
    l.cancelBaseChange_mem_weightFiltration_conjCocharacter_iff] at hx
  have h := Comodule.convolutionAction_mem_of_endOfPoint_one_tmul_mem hg' hx
    (Comodule.baseChangeDual F q)
  rwa [Comodule.convolutionAction_baseChangeDual, ← LinearMap.rTensor_baseChange,
    ← l.one_tmul_mem_towerWeightFiltration] at h

/-- **Eigenvectors at a generic point.** Let `E` be the fixed field of `σ`, let `l` be a cocharacter
over `F`, and let `g` be a point of `G` over `K` which is generic over `F`. Let `x` in `L ⊗[E] V` be
an eigenvector of `b ∘ (σ ⊗ id)` such that `1 ⊗ x` lies in step `i` of the filtration defined by the
conjugate of `l` by `g`. Then `x` comes from a subrepresentation `N` of `V` on which step `i` of the
filtration defined by `l` is everything. -/
theorem exists_subcomodule_towerWeightFiltration_eq_top {E L F K H V : Type*} [Field E] [Field L]
    [Algebra E L] [Field F] [Algebra E F] [Algebra L F] [IsScalarTower E L F] [CommRing K]
    [Algebra E K] [Algebra L K] [IsScalarTower E L K] [Algebra F K] [IsScalarTower E F K]
    [IsScalarTower L F K] [CommRing H] [HopfAlgebra E H] [AddCommGroup V] [Module E V]
    [Comodule E H V] (l : F ⊗[E] H →ₐc[F] LaurentPolynomial F) {g : WithConv (H →ₐ[E] K)}
    (hg : Function.Injective (AlgHom.baseChangePointsMulEquiv (K := F) g).ofConv) {σ : L ≃ₐ[E] L}
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L)) {b : WithConv (H →ₐ[E] L)}
    {x : L ⊗[E] V} {c : L}
    (hx : Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b x = c • x) {i : ℤ}
    (hi : 1 ⊗ₜ x ∈ (((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E F H K).symm.toBialgHom).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv g)).towerWeightFiltration L V i) :
    ∃ N : Subcomodule E H V, x ∈ N.toSubmodule.baseChange L ∧
      l.towerWeightFiltration L N i = ⊤ := by
  obtain ⟨N, hN⟩ := Comodule.exists_subcomodule_baseChange_eq_span_convolutionAction hσ hx
  refine ⟨N, hN ▸ Submodule.subset_span ⟨1, by simp⟩, ?_⟩
  -- step `i` for `V` contains all `1 ⊗ y` with `y` in the span of the translates of `x`
  have hU : N.toSubmodule.baseChange L ≤ ((l.towerWeightFiltration L V i).restrictScalars L).comap
      (TensorProduct.mk L F (L ⊗[E] V) 1) := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply]
    exact l.one_tmul_convolutionAction_mem_towerWeightFiltration hg hi q
  rw [l.towerWeightFiltration_eq_comap_of_injective N.subtype N.subtype_injective,
    ← LinearMap.range_le_iff_comap, LinearMap.range_baseChange, LinearMap.range_baseChange,
    N.range_subtype_toLinearMap, Submodule.baseChange_le_iff_le_comap]
  exact hU

end BialgHom
