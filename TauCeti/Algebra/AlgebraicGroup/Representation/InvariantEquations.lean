/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.Bialgebra.BiInvariant
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Representation.DefiningSubcomodule
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.LinearAlgebra.Exact

/-!
# Closed subgroups cut out by invariant functions

Let `G` be a closed subgroup of an affine group `G'` over a commutative ring `k`. In general `G` is
not cut out by functions on `G'` that are invariant under right translation by `G`: for the upper
triangular matrices in `SL₂` every invariant function is constant. This file shows that `G` can be
embedded in a larger group so that it is cut out by invariant functions, by adding a general linear
factor. If `G` is the stabilizer in `G'` of a submodule `U` of a projective representation `V` of
`G'`, and `U` is finitely generated and a direct summand of `V`, then there are an `m` and a
homomorphism `σ : G → GL_m` such that the graph

```text
G ⟶ G' × GL_m,   g ↦ (g, σ g)
```

is cut out by functions that are invariant under right translation by `G` and vanish at the
identity. Over a Dedekind domain every flat closed subgroup of a flat affine group `G'` that is
defined by finitely many equations is such a stabilizer. In particular every flat affine group of
finite type over a Dedekind domain is a closed subgroup of some `GL_n × GL_m` that is cut out by
invariant functions.

The homomorphism `σ` is the representation of `G` on `U`, or on `U × P` with `P` a trivial
representation that makes `U × P` free. Write `i : U → V` for the inclusion, suppose that `U` is
free, and write `c` for the coordinate on `GL_m = GL(U)`. The function `(h, c) ↦ h ∘ i ∘ c⁻¹` with
values in `Hom(U, V)` is invariant under right translation by `G`, because `g ∘ i = i ∘ σ(g)` for
`g` in `G`. If it has the value `i` at `(h, c)`, then `h ∘ i = i ∘ c`, so `h` preserves `U` and lies
in `G`, and `c = σ(h)`. So the entries of `h ∘ i ∘ c⁻¹ - i` are invariant equations for the graph.

## Main results

* `TauCeti.Comodule.exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants`: the graph of a
  stabilizer, over every commutative ring.
* `TauCeti.exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants_of_fg_ker`: the graph of a
  homomorphism of flat affine groups over a Dedekind domain whose kernel ideal is finitely
  generated, for instance of a closed subgroup defined by finitely many equations.
* `exists_bialgHom_coordinateHopfAlgebra_tensorProduct_surjective_forall_mem_span_rightInvariants`:
  flat affine groups of finite type over a Dedekind domain as subgroups of `GL_n × GL_m` cut out by
  invariant functions.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 4.27, for closed subgroups as stabilizers.
* A. Białynicki-Birula, G. Hochschild, G. D. Mostow, *Extensions of representations of algebraic
  linear groups*, Amer. J. Math. 85 (1963), for the observable subgroups of a linear algebraic group
  over a field, which are determined by the functions that they leave invariant.
-/

public section

open Coalgebra Matrix TensorProduct WithConv
open TauCeti.GeneralLinear

universe u v w

namespace TauCeti

section Graph

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {K : Type w} [CommRing K] [_root_.HopfAlgebra k K] {m : ℕ}

/-- The homomorphism `g ↦ (φ g, σ g)` of affine groups, on coordinate rings. -/
private noncomputable abbrev graphHom (φ : H →ₐc[k] K) (σ : coordinateHopfAlgebra k m →ₐc[k] K) :
    H ⊗[k] coordinateHopfAlgebra k m →ₐc[k] K :=
  (_root_.Bialgebra.mulBialgHom k K).comp (_root_.Bialgebra.TensorProduct.map φ σ)

private theorem mapDomain_graphHom (φ : H →ₐc[k] K) (σ : coordinateHopfAlgebra k m →ₐc[k] K)
    {A : Type*} [CommRing A] [Algebra k A] (g : WithConv (K →ₐ[k] A)) :
    BialgHom.mapDomain (graphHom φ σ) g =
      AffineGroup.Product.pointsMulEquiv.symm (BialgHom.mapDomain φ g, BialgHom.mapDomain σ g) := by
  rw [MulEquiv.eq_symm_apply, AffineGroup.Product.pointsMulEquiv_mapDomain_mulBialgHom_comp_map,
    MonoidHom.prod_apply]

variable {ι : Type*} (f : ι → Fin m → H)

/-- The entries of the function `(h, c) ↦ f(h) c⁻¹`, for a matrix `f` of functions of `h`. -/
private noncomputable def mulInvEntry (i : ι) (j : Fin m) : H ⊗[k] coordinateHopfAlgebra k m :=
  ∑ l, f i l ⊗ₜ HopfAlgebra.antipode k (genericMatrix k m l j)

private theorem pointsMulEquiv_symm_mulInvEntry {A : Type*} [CommRing A] [Algebra k A]
    (h : WithConv (H →ₐ[k] A)) (c : WithConv (coordinateHopfAlgebra k m →ₐ[k] A)) (i : ι)
    (j : Fin m) :
    (AffineGroup.Product.pointsMulEquiv.symm (h, c)).ofConv (mulInvEntry f i j) =
      ((fun l ↦ h.ofConv (f i l)) ᵥ* ((pointsMulEquiv m c)⁻¹ : GL (Fin m) A).val) j := by
  simp only [mulInvEntry, vecMul, dotProduct, coe_inv_pointsMulEquiv_apply, genericMatrix_apply,
    AffineGroup.Product.pointsMulEquiv_symm_apply, map_sum,
    Algebra.TensorProduct.productMap_apply_tmul]

private theorem counit_mulInvEntry (i : ι) (j : Fin m) :
    counit (R := k) (mulInvEntry (k := k) f i j) = counit (R := k) (f i j) := by
  have h := pointsMulEquiv_symm_mulInvEntry f (1 : WithConv (H →ₐ[k] k)) 1 i j
  rw [Prod.mk_one_one, map_one] at h
  simpa [AlgHom.convOne_apply] using h

variable {f} {φ : H →ₐc[k] K} {σ : coordinateHopfAlgebra k m →ₐc[k] K}

/-- The equation `f(h g) = f(h) σ(g)` at points, if it holds for the universal points. -/
private theorem ofConv_mul_mapDomain_apply
    (hf : ∀ i l, (φ : H →ₐ[k] K).toLinearMap.lTensor H (comul (R := k) (f i l)) =
      ∑ j, f i j ⊗ₜ σ (genericMatrix k m j l))
    {A : Type*} [CommRing A] [Algebra k A] (h : WithConv (H →ₐ[k] A)) (g : WithConv (K →ₐ[k] A))
    (i : ι) :
    (fun l ↦ (h * BialgHom.mapDomain φ g).ofConv (f i l)) =
      (fun l ↦ h.ofConv (f i l)) ᵥ* (pointsMulEquiv m (BialgHom.mapDomain σ g)).val := by
  ext l
  have := AlgHom.convMul_toConv_comp_apply h.ofConv g.ofConv (φ : H →ₐ[k] K) (f i l)
  rw [hf] at this
  rw [BialgHom.mapDomain_apply]
  refine this.trans ?_
  simp [vecMul, dotProduct, genericMatrix_apply]

/-- If `f(h g) = f(h) σ(g)` for `g` in `G`, then `f(h) c⁻¹` is invariant under right translation by
the graph of `σ`. -/
private theorem mulInvEntry_mem_rightInvariants
    (hf : ∀ i l, (φ : H →ₐ[k] K).toLinearMap.lTensor H (comul (R := k) (f i l)) =
      ∑ j, f i j ⊗ₜ σ (genericMatrix k m j l)) (i : ι) (j : Fin m) :
    mulInvEntry f i j ∈
      (graphHom φ σ : H ⊗[k] coordinateHopfAlgebra k m →ₐ[k] K).rightInvariants := by
  rw [AlgHom.mem_rightInvariants_iff_convMul_includeLeft_includeRight]
  let T := H ⊗[k] coordinateHopfAlgebra k m
  let t : WithConv (T →ₐ[k] T ⊗[k] K) := toConv Algebra.TensorProduct.includeLeft
  let g : WithConv (K →ₐ[k] T ⊗[k] K) := toConv Algebra.TensorProduct.includeRight
  obtain ⟨⟨h, c⟩, ht⟩ := AffineGroup.Product.pointsMulEquiv.symm.surjective t
  have : (t * BialgHom.mapDomain (graphHom φ σ) g).ofConv (mulInvEntry f i j) =
      t.ofConv (mulInvEntry f i j) := by
    rw [mapDomain_graphHom, ← ht, ← map_mul, Prod.mk_mul_mk, pointsMulEquiv_symm_mulInvEntry,
      pointsMulEquiv_symm_mulInvEntry, ofConv_mul_mapDomain_apply hf, map_mul, _root_.mul_inv_rev,
      Units.val_mul, vecMul_vecMul, ← mul_assoc]
    simp
  rwa [BialgHom.mapDomain_apply] at this

/-- The graph of `σ` is cut out by invariant functions if it consists of the pairs `(h, c)` with
`f(h) = f(1) c`, for a matrix `f` of functions with `f(h g) = f(h) σ(g)`. -/
private theorem mem_span_rightInvariants_of_graphHom_eq_zero
    (hf : ∀ i l, (φ : H →ₐ[k] K).toLinearMap.lTensor H (comul (R := k) (f i l)) =
      ∑ j, f i j ⊗ₜ σ (genericMatrix k m j l))
    (hgraph : ∀ (A : Type (max u v)) [CommRing A] [Algebra k A] (h : WithConv (H →ₐ[k] A))
      (c : GL (Fin m) A),
        (∀ i, (fun l ↦ h.ofConv (f i l)) = (fun l ↦ algebraMap k A (counit (f i l))) ᵥ* c.val) →
        ∃ g : WithConv (K →ₐ[k] A), BialgHom.mapDomain φ g = h ∧
          pointsMulEquiv m (BialgHom.mapDomain σ g) = c)
    {x : H ⊗[k] coordinateHopfAlgebra k m} (hx : graphHom φ σ x = 0) :
    x ∈ Ideal.span {y | y ∈
      (graphHom φ σ : H ⊗[k] coordinateHopfAlgebra k m →ₐ[k] K).rightInvariants ∧
        counit (R := k) y = 0} := by
  set J := Ideal.span {y | y ∈
      (graphHom φ σ : H ⊗[k] coordinateHopfAlgebra k m →ₐ[k] K).rightInvariants ∧
        counit (R := k) y = 0}
  -- The universal point `(h, c)` of the subscheme cut out by the invariant functions.
  let t : WithConv (H ⊗[k] coordinateHopfAlgebra k m →ₐ[k] _ ⧸ J) := toConv (Ideal.Quotient.mkₐ k J)
  obtain ⟨⟨h, c⟩, ht⟩ := (AffineGroup.Product.pointsMulEquiv
    (R := k) (H₁ := H) (H₂ := coordinateHopfAlgebra k m)).symm.surjective t
  -- It satisfies `f(h) c⁻¹ = f(1)`, so it comes from a point `g` of `G`.
  obtain ⟨g, rfl, hg⟩ := hgraph _ h (pointsMulEquiv m c) fun i ↦ by
    have hone : (fun l ↦ h.ofConv (f i l)) ᵥ* ((pointsMulEquiv m c)⁻¹ : GL (Fin m) _).val =
        fun l ↦ algebraMap k _ (counit (f i l)) := by
      ext j
      rw [← pointsMulEquiv_symm_mulInvEntry, ht, ← counit_mulInvEntry, ← AlgHom.commutes t.ofConv,
        ← sub_eq_zero, ← map_sub]
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨?_, ?_⟩)
      · exact sub_mem (mulInvEntry_mem_rightInvariants hf i j) (Subalgebra.algebraMap_mem _ _)
      · simp
    rw [← hone, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
  rw [(pointsMulEquiv m).injective.eq_iff] at hg
  subst hg
  have hg : t = BialgHom.mapDomain (graphHom φ σ) g := ht.symm.trans (mapDomain_graphHom φ σ g).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine (DFunLike.congr_fun (congrArg ofConv hg) x).trans ?_
  rw [BialgHom.mapDomain_apply_apply, hx, map_zero]

end Graph

namespace Comodule

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {K : Type w} [CommRing K] [_root_.HopfAlgebra k K] {φ : H →ₐc[k] K}
  {V U : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] [AddCommGroup U] [Module k U]
  [Comodule k K U]

/-- If `h` maps the image of each basis vector of `U` into the scalar extension of `U`, then it maps
the image of every vector of `U` there. -/
private theorem endOfPoint_mem_range_of_basis {m : ℕ} (b : Module.Basis (Fin m) k U) (i : U →ₗ[k] V)
    {A : Type*} [CommRing A] [Algebra k A] (h : H →ₐ[k] A)
    (hb : ∀ l, endOfPoint V h (1 ⊗ₜ i (b l)) ∈ LinearMap.range (i.baseChange A)) (x : U) :
    endOfPoint V h (1 ⊗ₜ i x) ∈ LinearMap.range (i.baseChange A) := by
  have hle : Submodule.span k (Set.range b) ≤
      ((LinearMap.range (i.baseChange A)).restrictScalars k).comap
        ((endOfPoint V h).restrictScalars k ∘ₗ TensorProduct.mk k A V 1 ∘ₗ i) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hb)
  exact hle (b.mem_span x)

/-- The graph of the representation of `G` on a free module `U`, if `G` is the stabilizer of `U` in
a representation `V` of `G'`. -/
private theorem mem_span_rightInvariants_of_graphHom_coordinateBialgHom_eq_zero {m : ℕ}
    [Module.Projective k V] (b : Module.Basis (Fin m) k U) (i : U →ₗ[k] V)
    (r : V →ₗ[k] U) (hr : r ∘ₗ i = .id)
    (hi : (φ : H →ₐ[k] K).toLinearMap.lTensor V ∘ₗ coact ∘ₗ i = i.rTensor K ∘ₗ coact)
    (hstab : ∀ (A : Type (max u v)) [CommRing A] [Algebra k A] (h : WithConv (H →ₐ[k] A)),
      (∀ x, endOfPoint V h.ofConv (1 ⊗ₜ i x) ∈ LinearMap.range (i.baseChange A)) →
        ∃ g : WithConv (K →ₐ[k] A), BialgHom.mapDomain φ g = h)
    {x : H ⊗[k] coordinateHopfAlgebra k m}
    (hx : graphHom φ (coordinateBialgHom (H := K) b) x = 0) :
    x ∈ Ideal.span {y | y ∈ (graphHom φ (coordinateBialgHom (H := K) b) :
      H ⊗[k] coordinateHopfAlgebra k m →ₐ[k] K).rightInvariants ∧ counit (R := k) y = 0} := by
  -- The coordinates of `h ∘ i`.
  let f (ξ : Module.Dual k V) (l : Fin m) : H := matrixCoefficient ξ (i (b l))
  have hf (ξ : Module.Dual k V) (l : Fin m) :
      (φ : H →ₐ[k] K).toLinearMap.lTensor H (comul (R := k) (f ξ l)) =
        ∑ j, f ξ j ⊗ₜ coordinateBialgHom (H := K) b (genericMatrix k m j l) := by
    have h1 := congrArg ((matrixCoefficientLinear (R := k) (C := H) ξ).rTensor K)
      (LinearMap.congr_fun hi (b l))
    simp only [LinearMap.comp_apply] at h1
    rw [coact_basis_eq_sum_coefficientMatrix, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor] at h1
    rw [comul_matrixCoefficient, ← LinearMap.comp_apply, LinearMap.lTensor_comp_map,
      LinearMap.comp_id, h1]
    simp [f, genericMatrix_apply]
  refine mem_span_rightInvariants_of_graphHom_eq_zero hf (fun A _ _ h c hc ↦ ?_) hx
  -- If `f(h) = f(1) c`, then `h` preserves `U`, so it is a point `g` of `G`.
  have hact (l : Fin m) : i.baseChange A (∑ j, c.val j l ⊗ₜ b j) =
      endOfPoint V h.ofConv (1 ⊗ₜ i (b l)) := by
    refine Module.Dual.eq_of_baseChange_eq fun ξ ↦ ?_
    rw [← Module.Dual.baseChangeEvaluation_one_tmul, baseChangeEvaluation_endOfPoint_tmul]
    simpa [f, vecMul, dotProduct, mul_comm] using (congrFun (hc ξ) l).symm
  obtain ⟨g, rfl⟩ := hstab A h (endOfPoint_mem_range_of_basis b i h.ofConv fun l ↦ ⟨_, hact l⟩)
  refine ⟨g, rfl, ?_⟩
  -- The functionals `b.coord j ∘ r` on `V` restrict to the coordinates of `U`, so `c = σ(g)`.
  have hg (ξ) := (ofConv_mul_mapDomain_apply hf 1 g ξ).symm.trans
    ((congrArg (fun h : WithConv (H →ₐ[k] A) ↦ fun l ↦ h.ofConv (f ξ l)) (one_mul _)).trans (hc ξ))
  ext j l
  have := congrFun (hg (b.coord j ∘ₗ r)) l
  have hδ (l) : counit (R := k) (f (b.coord j ∘ₗ r) l) = (1 : Matrix _ _ k) j l := by
    simp [f, ← LinearMap.comp_apply r, hr, Matrix.one_apply, Finsupp.single_apply]
  simp only [AlgHom.convOne_apply, hδ] at this
  simpa [vecMul, dotProduct, Matrix.one_apply] using this

/-- **The graph of a stabilizer is cut out by invariant functions.** Let `φ : H →ₐc[k] K` present a
homomorphism `G → G'` of affine groups, let `V` be a projective representation of `G'` and let `U`
be a finitely generated representation of `G`, with a `G`-equivariant map `i : U → V` that has a
linear retraction. Suppose that every point of `G'` that preserves `U` comes from `G`. Then
there are an `m` and a homomorphism `σ : G → GL_m` such that the equations of the image of
`G → G' × GL_m`, `g ↦ (g, σ g)`, are generated by functions that are invariant under right
translation by `G` and vanish at the identity. -/
theorem exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants [Module.Finite k U]
    [Module.Projective k V] (i : U →ₗ[k] V)
    (r : V →ₗ[k] U) (hr : r ∘ₗ i = .id)
    (hi : (φ : H →ₐ[k] K).toLinearMap.lTensor V ∘ₗ coact ∘ₗ i = i.rTensor K ∘ₗ coact)
    (hstab : ∀ (A : Type (max u v)) [CommRing A] [Algebra k A] (h : WithConv (H →ₐ[k] A)),
      (∀ x, endOfPoint V h.ofConv (1 ⊗ₜ i x) ∈ LinearMap.range (i.baseChange A)) →
        ∃ g : WithConv (K →ₐ[k] A), BialgHom.mapDomain φ g = h) :
    ∃ (m : ℕ) (Φ : H ⊗[k] coordinateHopfAlgebra k m →ₐc[k] K),
      Φ.comp Bialgebra.TensorProduct.includeLeft = φ ∧
      ∀ x, Φ x = 0 → x ∈ Ideal.span {y |
        y ∈ (Φ : H ⊗[k] coordinateHopfAlgebra k m →ₐ[k] K).rightInvariants ∧
          counit (R := k) y = 0} := by
  have : Module.Projective k U := .of_split i r hr
  -- Add a trivial representation `P` to both sides to make `U` free.
  obtain ⟨P, _, _, _, _, m, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin k U
  let : Comodule k K P := trivial
  let : Comodule k H P := trivial
  let : Comodule k K (U × P) := Comodule.Prod
  let : Comodule k H (V × P) := Comodule.Prod
  refine ⟨m, graphHom φ _, Bialgebra.TensorProduct.mulBialgHom_comp_map_comp_includeLeft _ _,
    fun x ↦ mem_span_rightInvariants_of_graphHom_coordinateBialgHom_eq_zero
      ((Pi.basisFun k (Fin m)).map e.symm) (i.prodMap .id) (r.prodMap .id) ?_ ?_
      fun A _ _ h hh ↦ hstab A h fun x ↦ ?_⟩
  · rw [LinearMap.prodMap_comp, hr, LinearMap.id_comp, LinearMap.prodMap_id]
  · refine LinearMap.prod_ext ?_ ?_
    · ext x
      have h1 := congrArg (TensorProduct.map (LinearMap.inl k V P) .id) (LinearMap.congr_fun hi x)
      simp only [LinearMap.comp_apply] at h1
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
        LinearMap.map_comp_lTensor, LinearMap.map_comp_rTensor] at h1
      have h2 : i.prodMap (LinearMap.id : P →ₗ[k] P) (LinearMap.inl k U P x) =
          LinearMap.inl k V P (i x) := by simp
      simp only [LinearMap.comp_apply, Prod_coact, h2, prodCoact_inl]
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.rTensor _ _),
        LinearMap.lTensor_comp_map, LinearMap.rTensor_comp_map, LinearMap.prodMap_comp_inl,
        LinearMap.comp_id, ← h1, LinearMap.id_comp]
    · ext y
      simp
  · obtain ⟨z, hz⟩ := hh (x, 0)
    have h1 := LinearMap.congr_fun (baseChange_comp_endOfPoint
      (prodFst (R := k) (C := H) (M := V) (N := P)) h.ofConv) (1 ⊗ₜ (i x, 0))
    refine ⟨(LinearMap.fst k U P).baseChange A z, ?_⟩
    have h2 := congrArg ((LinearMap.fst k V P).baseChange A) hz
    simp only [LinearMap.comp_apply, prodFst_toLinearMap, LinearMap.baseChange_tmul,
      LinearMap.fst_apply] at h1
    rw [← h1]
    refine Eq.trans ?_ h2
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, LinearMap.fst_comp_prodMap]

end Comodule

section Dedekind

open Comodule

variable {k : Type u} [CommRing k] [IsDedekindDomain k]

/-- The case of a subgroup given by a Hopf ideal: it is the stabilizer of its defining subspace in a
finite regular subcomodule. -/
private theorem HopfIdeal.exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants
    {H : _root_.CommHopfAlgCat.{v} k} [Module.Flat k H] (I : HopfIdeal k H) (hI : I.toIdeal.FG)
    [Module.Flat k (CommHopfAlgCat.quotient H I)] :
    ∃ (m : ℕ) (Φ : H ⊗[k] coordinateHopfAlgebra k m →ₐc[k] CommHopfAlgCat.quotient H I),
      Φ.comp Bialgebra.TensorProduct.includeLeft = (CommHopfAlgCat.mkQuotient H I).hom ∧
      ∀ x, Φ x = 0 → x ∈ Ideal.span {y |
        y ∈ (Φ : H ⊗[k] coordinateHopfAlgebra k m →ₐ[k]
          CommHopfAlgCat.quotient H I).rightInvariants ∧ counit (R := k) y = 0} := by
  obtain ⟨W, hW, hgen⟩ := I.exists_finite_subcomodule_generating_of_flat hI
  have : Module.IsTorsionFree k H := Module.Flat.isTorsionFree
  have : Module.IsTorsionFree k (CommHopfAlgCat.quotient H I) := Module.Flat.isTorsionFree
  have hproj (P : Type v) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module.IsTorsionFree k P] : Module.Projective k P :=
    have := Module.finitePresentation_of_finite k P
    Module.Flat.projective_of_finitePresentation
  -- The type `W` is by definition the type of its underlying submodule, and so is `U` below.
  let : AddCommGroup W := inferInstanceAs (AddCommGroup W.toSubmodule)
  have : Module.Finite k W := hW
  have : Module.IsTorsionFree k W := inferInstanceAs (Module.IsTorsionFree k W.toSubmodule)
  have : Module.Projective k W := hproj W
  let _ : Comodule k (CommHopfAlgCat.quotient H I) W :=
    Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  let U := I.definingSubcomodule W
  let : AddCommGroup U := inferInstanceAs (AddCommGroup U.toSubmodule)
  have : Module.Finite k U := inferInstanceAs (Module.Finite k U.toSubmodule)
  have : Module.IsTorsionFree k U := inferInstanceAs (Module.IsTorsionFree k U.toSubmodule)
  have : Module.Projective k U := hproj U
  -- `U` is a direct summand of `W`, because `W / U` embeds in the coordinate ring of the subgroup.
  obtain ⟨r, hr⟩ : ∃ r : W →ₗ[k] U.toSubmodule, r ∘ₗ U.toSubmodule.subtype = .id := by
    let q : W →ₗ[k] CommHopfAlgCat.quotient H I :=
      (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap ∘ₗ SMulMemClass.subtype W
    have hU : U.toSubmodule = LinearMap.ker q := by
      ext x
      exact (I.mem_definingSubcomodule W x).trans Ideal.Quotient.eq_zero_iff_mem.symm
    have : Module.Projective k (LinearMap.range q) := hproj _
    exact hU ▸ LinearMap.exists_leftInverse_subtype_ker_of_projective_range q
  refine Comodule.exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants
    U.subtype.toLinearMap r (by rw [Subcomodule.subtype_toLinearMap]; exact hr)
    U.subtype.map_coact.symm fun A _ _ h hh ↦ ?_
  obtain ⟨g, hg⟩ := I.mem_quotientPointsSubgroup_of_mapsTo_definingSubspace W hgen (.of k A) h <| by
    have hrange : LinearMap.range (U.subtype.toLinearMap.baseChange A) =
        (I.definingSubspace W).baseChange A := by
      rw [LinearMap.range_baseChange, Subcomodule.range_subtype_toLinearMap,
        I.definingSubcomodule_toSubmodule]
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, ← hrange]
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul a x =>
      have hx : (x : W) ∈ U :=
        (I.mem_definingSubcomodule W x).2 ((I.mem_definingSubspace W x).1 x.property)
      simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Subcomodule.subtype_toLinearMap, LinearMap.baseChange_tmul, SMulMemClass.subtype_apply,
        Submodule.subtype_apply] using Submodule.smul_mem _ a (hh ⟨x, hx⟩)
  exact ⟨g, (congrFun (CommHopfAlgCat.coe_quotientPointsHom H I _) g).symm.trans hg⟩

variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H] [Module.Flat k H]
  {K : Type w} [CommRing K] [_root_.HopfAlgebra k K] [Module.Flat k K]

/-- **Subgroups over a Dedekind domain.** Let `φ : H →ₐc[k] K` present a homomorphism `G → G'` of
flat affine groups over a Dedekind domain whose kernel ideal is finitely generated, for instance the
inclusion of a closed subgroup defined by finitely many equations. Then there are an `m` and a
homomorphism `σ : G → GL_m` such that the equations of the image of `G → G' × GL_m`,
`g ↦ (g, σ g)`, are generated by functions that are invariant under right translation by `G` and
vanish at the identity. -/
theorem exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants_of_fg_ker
    (φ : H →ₐc[k] K) (hker : (RingHom.ker ((φ : H →ₐ[k] K) : H →+* K)).FG) :
    ∃ (m : ℕ) (Φ : H ⊗[k] coordinateHopfAlgebra k m →ₐc[k] K),
      Φ.comp Bialgebra.TensorProduct.includeLeft = φ ∧
      ∀ x, Φ x = 0 → x ∈ Ideal.span {y |
        y ∈ (Φ : H ⊗[k] coordinateHopfAlgebra k m →ₐ[k] K).rightInvariants ∧
          counit (R := k) y = 0} := by
  -- The quotient of `H` by the kernel of `φ` embeds in `K`, so it is flat.
  have : Module.IsTorsionFree k K := Module.Flat.isTorsionFree
  have : Module.IsTorsionFree k (H ⧸ RingHom.ker (φ.toAlgHom : H →+* K)) :=
    (Ideal.kerLiftAlg_injective φ.toAlgHom).moduleIsTorsionFree _ (map_smul _)
  let I : HopfIdeal k (_root_.CommHopfAlgCat.of k H) := HopfIdeal.ker φ
  have hI : I.toIdeal = RingHom.ker ((φ : H →ₐ[k] K) : H →+* K) := HopfIdeal.ker_toIdeal φ
  have : Module.Flat k (CommHopfAlgCat.quotient (.of k H) I) :=
    .of_linearEquiv (Ideal.quotientEquivAlgOfEq k hI).toLinearEquiv
  obtain ⟨m, Φ, hΦ, h⟩ :=
    I.exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants (hI ▸ hker)
  let ψ : CommHopfAlgCat.quotient (.of k H) I →ₐc[k] K :=
    Bialgebra.Quotient.liftBialgHom I.toIdeal φ hI.le
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun y hy ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((HopfIdeal.mem_ker φ).2
      ((Bialgebra.Quotient.liftBialgHom_mk I.toIdeal φ hI.le y).symm.trans hy))
  refine ⟨m, ψ.comp Φ, ?_, fun x hx ↦ ?_⟩
  · rw [BialgHom.comp_assoc, hΦ]
    exact Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal φ hI.le
  · refine Ideal.span_mono ?_ (h x (hψ (hx.trans (map_zero ψ).symm)))
    rw [BialgHom.comp_toAlgHom]
    exact fun y hy ↦ ⟨AlgHom.rightInvariants_le_comp _ _ hy.1, hy.2⟩

/-- **Flat affine groups of finite type over a Dedekind domain.** Every flat affine group `G` of
finite type over a Dedekind domain is a closed subgroup of some `GL_n × GL_m` that is cut out by
functions that are invariant under right translation by `G` and vanish at the identity. -/
theorem
    exists_bialgHom_coordinateHopfAlgebra_tensorProduct_surjective_forall_mem_span_rightInvariants
    [Algebra.FiniteType k K] :
    ∃ (n m : ℕ) (Φ : coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k m →ₐc[k] K),
      Function.Surjective Φ ∧
      ∀ x, Φ x = 0 → x ∈ Ideal.span {y |
        y ∈ (Φ : coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k m →ₐ[k]
          K).rightInvariants ∧ counit (R := k) y = 0} := by
  obtain ⟨n, φ, hφ⟩ := Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective (k := k) (H := K)
  have : IsNoetherianRing (coordinateHopfAlgebra k n) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨m, Φ, hΦ, h⟩ :=
    exists_bialgHom_tensorProduct_forall_mem_span_rightInvariants_of_fg_ker φ
      (IsNoetherian.noetherian _)
  refine ⟨n, m, Φ, fun y ↦ ?_, h⟩
  obtain ⟨x, rfl⟩ := hφ y
  exact ⟨_, DFunLike.congr_fun hΦ x⟩

end Dedekind

end TauCeti
