/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Monoidal
public import TauCeti.Algebra.Category.PhiNLatticeModule.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Lattice.Basic
import TauCeti.Algebra.Module.Submodule.Bilinear
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The tensor product of `(φ, N)`-modules with a lattice

Let `M` and `M'` be `(φ, N)`-modules with a lattice over `(L, σ)`, with lattices `Λ ⊆ B ⊗[L] M` and
`Λ' ⊆ B ⊗[L] M'`, where `B` is the fraction ring of `A`. Their tensor product is the finite
isocrystal `M ⊗[L] M'`, with Frobenius `φ ⊗ φ'`, with the diagonal monodromy
`N ⊗ 1 + 1 ⊗ N'`, which again satisfies `N φ = c φ N`, and with the lattice `Λ Λ'`: the `A`-span
of the products `x y` in `B ⊗[L] (M ⊗[L] M')` of `x ∈ Λ` and `y ∈ Λ'`, where the product of
`b ⊗ m` and `b' ⊗ m'` is `b b' ⊗ (m ⊗ m')`. This lattice is free and full, and the abstract
tensor product `Λ ⊗[A] Λ'` maps isomorphically onto it. The tensor product of morphisms is the
tensor product of their linear maps.

When `B` is a field, the unit object is the unit isocrystal `L` with zero monodromy and the
lattice `A (1 ⊗ 1)`. The associator, the unitors and the symmetry of `L`-vector spaces respect the
lattices, so `(φ, N)`-modules with a lattice form a symmetric monoidal category, and the
forgetful functor to finite isocrystals is a symmetric monoidal functor.

For Colmez and Nizioł's filtered `(φ, N)`-modules over `C`, with `A = B_dR⁺` and `B = B_dR`, this
is the tensor product `(M, Λ) ⊗ (M', Λ')` with diagonal operators and the lattice `Λ ⊗ Λ'`. The
vector bundle on the Fargues–Fontaine curve glued from `(M, Λ) ⊗ (M', Λ')` should be the tensor
product of the two bundles; that statement needs the curve and is not proved here.

## Main definitions

* `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the monoidal structure, with tensor product
  `M ⊗[L] M'` carrying `φ ⊗ φ'`, `N ⊗ 1 + 1 ⊗ N'` and the lattice `Λ Λ'`, and unit the unit
  isocrystal with lattice `A (1 ⊗ 1)`.
* The `SymmetricCategory` instance; the braiding is the symmetry `x ⊗ y ↦ y ⊗ x`.
* `TauCeti.PhiNLatticeModule.latticeTensorObjEquiv`: the isomorphism `Λ ⊗[A] Λ' ≃ Λ Λ'`.

## Main results

* `TauCeti.PhiNLatticeModule.tensorObj_monodromy_tmul`: the monodromy of `M ⊗ M'` sends `x ⊗ y`
  to `N x ⊗ y + x ⊗ N' y`.
* `TauCeti.PhiNLatticeModule.lattice_tensorObj_eq_map₂`: the lattice of `M ⊗ M'` is the image of
  `Λ × Λ'` under the bilinear product `TensorProduct.AlgebraTensorModule.tmulBaseChange`.
* `TauCeti.PhiNLatticeModule.lattice_tensorObj_eq_span`: the lattice of `M ⊗ M'` is the `A`-span
  of the products of the vectors of `Λ` and `Λ'`.
* `TauCeti.PhiNLatticeModule.coe_latticeTensorObjEquiv_tmul`: `Λ ⊗[A] Λ' ≃ Λ Λ'` sends `x ⊗ y`
  to the product `x y`.
* `TauCeti.PhiNLatticeModule.latticeMap_tensorHom_comp_latticeTensorObjEquiv`: that isomorphism
  is natural in morphisms.
* `TauCeti.PhiNLatticeModule.tensorUnit_eq`: the unit is `trivialLine σ c A 1`.
* `TauCeti.PhiNLatticeModule.hom_tensorHom`, `TauCeti.PhiNLatticeModule.hom_hom_associator` and
  their companions: the underlying linear maps of the monoidal structure maps are those of
  `L`-vector spaces.
* The `Functor.Monoidal` and `Functor.Braided` instances on
  `TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal`, whose comparison maps are identities
  (`TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal_μ` and its companions).

## Implementation notes

As for finite isocrystals in `TauCeti.Algebra.Category.FiniteIsocrystal.Monoidal`, the monoidal
structure is `Monoidal.induced` along the faithful forgetful functor, here to finite isocrystals,
and the braiding is transported with `BraidedCategory.ofFaithful`. Only the lattice conditions
are new: they follow from the compatibility of the product `B ⊗[L] M × B ⊗[L] M' → B ⊗[L] (M ⊗ M')`
with the associator, unitors and symmetry, proved in
`TauCeti.LinearAlgebra.TensorProduct.Tower`, together with the associativity
`Submodule.map₂_assoc` of spans of products.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §5.3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §10.1.
-/

public section

open CategoryTheory Module TensorProduct Submodule
open TensorProduct.AlgebraTensorModule (distribBaseChange tmulBaseChange)
open scoped MonoidalCategory

universe u v w

namespace TauCeti

namespace PhiNLatticeModule

/-! ### The tensor product of two objects and of two morphisms -/

section Tensor

variable {E : Type*} [CommRing E] {L : Type u} [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra A B] [Algebra L B]
  [IsFractionRing A B]

namespace instMonoidalCategory

/-- Auxiliary definition used to build `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the
tensor lattice of `M` and `M'` in `(B ⊗[L] M) ⊗[B] (B ⊗[L] M')`, spanned by the `x ⊗ y` with
`x ∈ Λ` and `y ∈ Λ'`. -/
noncomputable abbrev tensorLattice (M M' : PhiNLatticeModule.{u} σ c A B) :
    Submodule A ((B ⊗[L] M) ⊗[B] (B ⊗[L] M')) :=
  map₂ ((TensorProduct.mk B (B ⊗[L] M) (B ⊗[L] M')).restrictScalars₁₂ A A) M.lattice M'.lattice

/-- Auxiliary definition used to build `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the
inverse of `distribBaseChange` identifies `tensorLattice M M'` with its image in
`B ⊗[L] (M ⊗[L] M')`, the lattice of `M ⊗ M'`. -/
noncomputable abbrev tensorLatticeEquiv (M M' : PhiNLatticeModule.{u} σ c A B) :
    tensorLattice M M' ≃ₗ[A]
      (tensorLattice M M').map ((distribBaseChange L B M M').symm.toLinearMap.restrictScalars A) :=
  Submodule.equivMapOfInjective ((distribBaseChange L B M M').symm.toLinearMap.restrictScalars A)
    (distribBaseChange L B M M').symm.injective _

/-- The image of `tensorLattice M M'` in `B ⊗[L] (M ⊗[L] M')` is a full lattice. -/
theorem isFullLattice_map_tensorLattice (M M' : PhiNLatticeModule.{u} σ c A B) :
    ((tensorLattice M M').map
      ((distribBaseChange L B M M').symm.toLinearMap.restrictScalars A)).IsFullLattice B :=
  haveI := isFullLattice_map₂_tensorProductMk_of_isLocalization (K := B) M.lattice M'.lattice
    (nonZeroDivisors A)
  IsFullLattice.map (A := B) (V := (B ⊗[L] M) ⊗[B] (B ⊗[L] M')) (W := B ⊗[L] (M ⊗[L] M'))
    (tensorLattice M M') (distribBaseChange L B M M').symm

/-- Auxiliary definition used to build `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the
tensor product `M ⊗[L] M'` with Frobenius `φ ⊗ φ'`, monodromy `N ⊗ 1 + 1 ⊗ N'` and the lattice
spanned by the products of the two lattices, the image of `tensorLattice M M'` under the inverse
of `distribBaseChange`. -/
noncomputable abbrev tensorObj (M M' : PhiNLatticeModule.{u} σ c A B) :
    PhiNLatticeModule.{u} σ c A B :=
  haveI := isFullLattice_map_tensorLattice M M'
  haveI := Module.Free.of_equiv (tensorLatticeEquiv M M')
  of σ c (M ⊗[L] M') (TensorProduct.map M.frobenius M'.frobenius)
    (FiniteIsocrystal.map_frobenius_bijective M.toFiniteIsocrystal M'.toFiniteIsocrystal)
    (M.monodromy.rTensor M' + M'.monodromy.lTensor M)
    (fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul x y =>
        simp [monodromy_frobenius, smul_tmul', tmul_smul, smul_add]
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, smul_add] at hx hy ⊢
        convert congrArg₂ (· + ·) hx hy using 1)
    ((tensorLattice M M').map ((distribBaseChange L B M M').symm.toLinearMap.restrictScalars A))

end instMonoidalCategory

open instMonoidalCategory

private theorem lattice_tensorObj_eq_map₂_aux (M M' : PhiNLatticeModule.{u} σ c A B) :
    (tensorObj M M').lattice =
      map₂ ((tmulBaseChange L B M M').restrictScalars₁₂ A A) M.lattice M'.lattice := by
  rw [AlgebraTensorModule.tmulBaseChange_eq]
  exact map_map₂ _ _ _ _

namespace instMonoidalCategory

/-- Auxiliary definition used to build `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the
tensor product of two morphisms, the tensor product of their linear maps. -/
noncomputable abbrev tensorHom {M₁ M₂ M₃ M₄ : PhiNLatticeModule.{u} σ c A B} (f : M₁ ⟶ M₂)
    (g : M₃ ⟶ M₄) : tensorObj M₁ M₃ ⟶ tensorObj M₂ M₄ :=
  ofHom (TensorProduct.map f.hom g.hom)
    (fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul x y => simp
      | add x y hx hy => simp_all)
    (LinearMap.congr_fun (TensorProduct.ext' fun x y => by simp :
      TensorProduct.map f.hom g.hom ∘ₗ (M₁.monodromy.rTensor M₃ + M₃.monodromy.lTensor M₁) =
        (M₂.monodromy.rTensor M₄ + M₄.monodromy.lTensor M₂) ∘ₗ TensorProduct.map f.hom g.hom))
    (fun w hw => by
      rw [lattice_tensorObj_eq_map₂_aux] at hw ⊢
      refine mem_comap.1 ((map₂_le (r := comap
        (((TensorProduct.map f.hom g.hom).baseChange B).restrictScalars A) _)).2
          (fun x hx y hy => ?_) hw)
      have := apply_mem_map₂ ((tmulBaseChange L B M₂ M₄).restrictScalars₁₂ A A)
        (f.baseChange_mem_lattice hx) (g.baseChange_mem_lattice hy)
      simpa [AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange] using this)

end instMonoidalCategory

private theorem map_lattice_assoc (M₁ M₂ M₃ : PhiNLatticeModule.{u} σ c A B) :
    (tensorObj (tensorObj M₁ M₂) M₃).lattice.map
        (((TensorProduct.assoc L M₁ M₂ M₃).toLinearMap.baseChange B).restrictScalars A) =
      (tensorObj M₁ (tensorObj M₂ M₃)).lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_tensorObj_eq_map₂_aux,
    lattice_tensorObj_eq_map₂_aux, lattice_tensorObj_eq_map₂_aux, map_map₂]
  exact map₂_assoc (fun x y z => by
    simpa using AlgebraTensorModule.baseChange_assoc_distribBaseChange_symm_tmul x y z) _ _ _

private theorem map_lattice_comm (M M' : PhiNLatticeModule.{u} σ c A B) :
    (tensorObj M M').lattice.map
        (((TensorProduct.comm L M M').toLinearMap.baseChange B).restrictScalars A) =
      (tensorObj M' M).lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_tensorObj_eq_map₂_aux, map_map₂,
    ← map₂_flip ((tmulBaseChange L B M' M).restrictScalars₁₂ A A)]
  congr 1
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simpa using AlgebraTensorModule.baseChange_comm_distribBaseChange_symm_tmul x y

end Tensor

/-! ### The symmetric monoidal structure -/

section Monoidal

variable {E : Type*} [CommRing E] {L : Type u} [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {A : Type v} {B : Type w} [CommRing A] [Field B] [Algebra A B] [Algebra L B]
  [IsFractionRing A B]

open instMonoidalCategory

private theorem map_lattice_lid (M : PhiNLatticeModule.{u} σ c A B) :
    (tensorObj (trivialLine σ c A 1) M).lattice.map
        (((TensorProduct.lid L M).toLinearMap.baseChange B).restrictScalars A) = M.lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_trivialLine, map₂_span_singleton_eq_map,
    ← Submodule.map_comp]
  convert map_id M.lattice
  refine LinearMap.ext fun x => ?_
  simpa using AlgebraTensorModule.baseChange_lid_distribBaseChange_symm_one_tmul x

private theorem map_lattice_rid (M : PhiNLatticeModule.{u} σ c A B) :
    (tensorObj M (trivialLine σ c A 1)).lattice.map
        (((TensorProduct.rid L M).toLinearMap.baseChange B).restrictScalars A) = M.lattice := by
  rw [lattice_tensorObj_eq_map₂_aux, lattice_trivialLine, map₂_span_singleton_eq_map_flip,
    ← Submodule.map_comp]
  convert map_id M.lattice
  refine LinearMap.ext fun x => ?_
  simpa using AlgebraTensorModule.baseChange_rid_distribBaseChange_symm_tmul_one x

namespace instMonoidalCategory

/-- Auxiliary definition used to build `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the
associator `(M₁ ⊗ M₂) ⊗ M₃ ≅ M₁ ⊗ (M₂ ⊗ M₃)` of `L`-vector spaces. -/
noncomputable def associator (M₁ M₂ M₃ : PhiNLatticeModule.{u} σ c A B) :
    tensorObj (tensorObj M₁ M₂) M₃ ≅ tensorObj M₁ (tensorObj M₂ M₃) :=
  isoMk (TensorProduct.assoc L M₁ M₂ M₃)
    (LinearMap.congr_fun (TensorProduct.ext_threefold fun x y z => by simp :
      (TensorProduct.assoc L M₁ M₂ M₃).toLinearMap ∘ₛₗ
          (tensorObj (tensorObj M₁ M₂) M₃).frobenius =
        (tensorObj M₁ (tensorObj M₂ M₃)).frobenius ∘ₛₗ
          (TensorProduct.assoc L M₁ M₂ M₃).toLinearMap))
    (LinearMap.congr_fun (TensorProduct.ext_threefold fun x y z => by
        simp [add_assoc] :
      (TensorProduct.assoc L M₁ M₂ M₃).toLinearMap ∘ₗ
          (tensorObj (tensorObj M₁ M₂) M₃).monodromy =
        (tensorObj M₁ (tensorObj M₂ M₃)).monodromy ∘ₗ
          (TensorProduct.assoc L M₁ M₂ M₃).toLinearMap))
    (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_assoc M₁ M₂ M₃))

/-- Auxiliary definition used to build `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the left
unitor `L ⊗ M ≅ M` of `L`-vector spaces. -/
noncomputable def leftUnitor (M : PhiNLatticeModule.{u} σ c A B) :
    tensorObj (trivialLine σ c A 1) M ≅ M :=
  isoMk (TensorProduct.lid L M)
    (fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul a x => simp
      | add x y hx hy => simp_all)
    (fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul a x => simp
      | add x y _hx _hy => simp_all)
    (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_lid M))

/-- Auxiliary definition used to build `TauCeti.PhiNLatticeModule.instMonoidalCategory`: the
right unitor `M ⊗ L ≅ M` of `L`-vector spaces. -/
noncomputable def rightUnitor (M : PhiNLatticeModule.{u} σ c A B) :
    tensorObj M (trivialLine σ c A 1) ≅ M :=
  isoMk (TensorProduct.rid L M)
    (fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul x a => simp
      | add x y hx hy => simp_all)
    (fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul x a => simp
      | add x y _hx _hy => simp_all)
    (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_rid M))

/-- Auxiliary definition used to build the braiding of `TauCeti.PhiNLatticeModule`: the symmetry
`M ⊗ M' ≅ M' ⊗ M` of `L`-vector spaces. -/
noncomputable def braiding (M M' : PhiNLatticeModule.{u} σ c A B) :
    tensorObj M M' ≅ tensorObj M' M :=
  isoMk (TensorProduct.comm L M M')
    (fun x => (TensorProduct.map_comm _ _ x).symm)
    (LinearMap.congr_fun (TensorProduct.ext' fun x y => by simp [add_comm] :
      (TensorProduct.comm L M M').toLinearMap ∘ₗ (tensorObj M M').monodromy =
        (tensorObj M' M).monodromy ∘ₗ (TensorProduct.comm L M M').toLinearMap))
    (baseChange_mem_lattice_iff_of_map_eq _ (map_lattice_comm M M'))

end instMonoidalCategory

noncomputable instance : MonoidalCategoryStruct (PhiNLatticeModule.{u} σ c A B) where
  tensorObj M M' := tensorObj M M'
  whiskerLeft M _ _ f := tensorHom (𝟙 M) f
  whiskerRight f M := tensorHom f (𝟙 M)
  tensorHom := tensorHom
  tensorUnit := trivialLine σ c A 1
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-! ### The tensor product, the unit and the structure maps -/

section Hom

variable {M₁ M₂ M₃ M₄ : PhiNLatticeModule.{u} σ c A B}

theorem tensorObj_frobenius (M M' : PhiNLatticeModule.{u} σ c A B) :
    (M ⊗ M').frobenius = TensorProduct.map M.frobenius M'.frobenius := (rfl)

/-- The monodromy of `M ⊗ M'` is the diagonal operator `N ⊗ 1 + 1 ⊗ N'`. -/
theorem tensorObj_monodromy (M M' : PhiNLatticeModule.{u} σ c A B) :
    (M ⊗ M').monodromy = M.monodromy.rTensor M' + M'.monodromy.lTensor M := (rfl)

@[simp]
theorem tensorObj_frobenius_tmul (M M' : PhiNLatticeModule.{u} σ c A B) (x : M) (y : M') :
    (M ⊗ M').frobenius (x ⊗ₜ[L] y) = M.frobenius x ⊗ₜ[L] M'.frobenius y := (rfl)

/-- On pure tensors, the monodromy of `M ⊗ M'` is `x ⊗ y ↦ N x ⊗ y + x ⊗ N' y`. -/
@[simp]
theorem tensorObj_monodromy_tmul (M M' : PhiNLatticeModule.{u} σ c A B) (x : M) (y : M') :
    (M ⊗ M').monodromy (x ⊗ₜ[L] y) = M.monodromy x ⊗ₜ[L] y + x ⊗ₜ[L] M'.monodromy y := (rfl)

/-- The lattice of `M ⊗ M'` is the image of the tensor lattice of `Λ` and `Λ'` in
`(B ⊗[L] M) ⊗[B] (B ⊗[L] M')` under the inverse of `distribBaseChange`, landing in
`B ⊗[L] (M ⊗[L] M')`. -/
theorem lattice_tensorObj (M M' : PhiNLatticeModule.{u} σ c A B) :
    (M ⊗ M').lattice =
      (map₂ ((TensorProduct.mk B (B ⊗[L] M) (B ⊗[L] M')).restrictScalars₁₂ A A)
        M.lattice M'.lattice).map
          ((distribBaseChange L B M M').symm.toLinearMap.restrictScalars A) := (rfl)

/-- The lattice of `M ⊗ M'` is the image of the products of the vectors of the two lattices under
the `A`-bilinear product `TensorProduct.AlgebraTensorModule.tmulBaseChange`. -/
theorem lattice_tensorObj_eq_map₂ (M M' : PhiNLatticeModule.{u} σ c A B) :
    (M ⊗ M').lattice =
      map₂ ((tmulBaseChange L B M M').restrictScalars₁₂ A A) M.lattice M'.lattice :=
  lattice_tensorObj_eq_map₂_aux M M'

/-- The lattice of `M ⊗ M'` is the `A`-span of the products of the vectors of the two lattices,
where `b ⊗ m` times `b' ⊗ m'` is `b b' ⊗ (m ⊗ m')`. -/
theorem lattice_tensorObj_eq_span (M M' : PhiNLatticeModule.{u} σ c A B) :
    (M ⊗ M').lattice = span A (Set.image2
      (fun x y => (distribBaseChange L B M M').symm (x ⊗ₜ[B] y)) M.lattice M'.lattice) :=
  (lattice_tensorObj_eq_map₂ M M').trans (by simp [map₂_eq_span_image2])

/-- The product of a vector of the lattice of `M` and one of the lattice of `M'` lies in the
lattice of `M ⊗ M'`. -/
theorem distribBaseChange_symm_tmul_mem_lattice_tensorObj {M M' : PhiNLatticeModule.{u} σ c A B}
    {x : B ⊗[L] M} {y : B ⊗[L] M'} (hx : x ∈ M.lattice) (hy : y ∈ M'.lattice) :
    (distribBaseChange L B M M').symm (x ⊗ₜ[B] y) ∈ (M ⊗ M').lattice :=
  mem_map_of_mem (apply_mem_map₂ _ hx hy)

/-- The unit object is the unit isocrystal `L` with zero monodromy and the lattice `A (1 ⊗ 1)`. -/
theorem tensorUnit_eq : 𝟙_ (PhiNLatticeModule.{u} σ c A B) = trivialLine σ c A 1 := (rfl)

@[simp]
theorem tensorUnit_frobenius_apply (a : L) :
    (𝟙_ (PhiNLatticeModule.{u} σ c A B)).frobenius a = σ a := (rfl)

@[simp]
theorem tensorUnit_monodromy : (𝟙_ (PhiNLatticeModule.{u} σ c A B)).monodromy = 0 := (rfl)

@[simp]
theorem lattice_tensorUnit :
    (𝟙_ (PhiNLatticeModule.{u} σ c A B)).lattice = span A {(1 : B) ⊗ₜ[L] (1 : L)} :=
  (lattice_trivialLine (σ := σ) (c := c) (A := A) (1 : Bˣ)).trans (by rw [Units.val_one])

@[simp]
theorem hom_tensorHom (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom := (rfl)

@[simp]
theorem hom_whiskerLeft (M : PhiNLatticeModule.{u} σ c A B) (f : M₁ ⟶ M₂) :
    (M ◁ f).hom = f.hom.lTensor M := (rfl)

@[simp]
theorem hom_whiskerRight (f : M₁ ⟶ M₂) (M : PhiNLatticeModule.{u} σ c A B) :
    (f ▷ M).hom = f.hom.rTensor M := (rfl)

@[simp]
theorem hom_hom_associator (M₁ M₂ M₃ : PhiNLatticeModule.{u} σ c A B) :
    (α_ M₁ M₂ M₃).hom.hom = (TensorProduct.assoc L M₁ M₂ M₃).toLinearMap :=
  isoMk_hom_hom _ _ _ _

@[simp]
theorem hom_inv_associator (M₁ M₂ M₃ : PhiNLatticeModule.{u} σ c A B) :
    (α_ M₁ M₂ M₃).inv.hom = (TensorProduct.assoc L M₁ M₂ M₃).symm.toLinearMap :=
  isoMk_inv_hom _ _ _ _

@[simp]
theorem hom_hom_leftUnitor (M : PhiNLatticeModule.{u} σ c A B) :
    (λ_ M).hom.hom = (TensorProduct.lid L M).toLinearMap :=
  isoMk_hom_hom _ _ _ _

@[simp]
theorem hom_inv_leftUnitor (M : PhiNLatticeModule.{u} σ c A B) :
    (λ_ M).inv.hom = (TensorProduct.lid L M).symm.toLinearMap :=
  isoMk_inv_hom _ _ _ _

@[simp]
theorem hom_hom_rightUnitor (M : PhiNLatticeModule.{u} σ c A B) :
    (ρ_ M).hom.hom = (TensorProduct.rid L M).toLinearMap :=
  isoMk_hom_hom _ _ _ _

@[simp]
theorem hom_inv_rightUnitor (M : PhiNLatticeModule.{u} σ c A B) :
    (ρ_ M).inv.hom = (TensorProduct.rid L M).symm.toLinearMap :=
  isoMk_inv_hom _ _ _ _

end Hom

/-! ### The lattice of a tensor product is the tensor product of the lattices -/

/-- The lattice of `M ⊗ M'` is the tensor product over `A` of the lattices of `M` and `M'`:
`x ⊗ y ↦ x y`. -/
noncomputable def latticeTensorObjEquiv (M M' : PhiNLatticeModule.{u} σ c A B) :
    M.lattice ⊗[A] M'.lattice ≃ₗ[A] (M ⊗ M').lattice :=
  (M.lattice.tensorProductEquiv (K := B) M'.lattice).trans (tensorLatticeEquiv M M')

@[simp]
theorem coe_latticeTensorObjEquiv_tmul (M M' : PhiNLatticeModule.{u} σ c A B) (x : M.lattice)
    (y : M'.lattice) :
    (latticeTensorObjEquiv M M' (x ⊗ₜ[A] y) : B ⊗[L] (M ⊗[L] M')) =
      (distribBaseChange L B M M').symm ((x : B ⊗[L] M) ⊗ₜ[B] (y : B ⊗[L] M')) := by
  simp only [latticeTensorObjEquiv, LinearEquiv.trans_apply, tensorProductEquiv_tmul]
  exact coe_equivMapOfInjective_apply _ _ _ _

/-- The isomorphism `Λ ⊗[A] Λ' ≃ Λ Λ'` is natural: it intertwines the tensor product of the
lattice maps of two morphisms with the lattice map of their tensor product. -/
theorem latticeMap_tensorHom_comp_latticeTensorObjEquiv
    {M₁ M₂ M₃ M₄ : PhiNLatticeModule.{u} σ c A B} (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) :
    latticeMap (f ⊗ₘ g) ∘ₗ (latticeTensorObjEquiv M₁ M₃).toLinearMap =
      (latticeTensorObjEquiv M₂ M₄).toLinearMap ∘ₗ
        TensorProduct.map (latticeMap f) (latticeMap g) := by
  refine TensorProduct.ext' fun x y => Subtype.ext ?_
  simp [AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange]

/-! ### The symmetric monoidal structure -/

noncomputable instance instMonoidalCategory : MonoidalCategory (PhiNLatticeModule.{u} σ c A B) :=
  Monoidal.induced forgetToFiniteIsocrystal
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq _ _ _ _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl
      whiskerRight_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl
      tensorHom_eq _ _ := by ext1; exact TensorProduct.ext' fun _ _ => rfl
      associator_eq _ _ _ := by
        ext1
        simp only [forgetToFiniteIsocrystal_map_hom, hom_hom_associator, Iso.trans_hom,
          FiniteIsocrystal.hom_comp, FiniteIsocrystal.hom_hom_associator]
        exact TensorProduct.ext (TensorProduct.ext rfl)
      leftUnitor_eq _ := by
        ext1
        simp only [forgetToFiniteIsocrystal_map_hom, hom_hom_leftUnitor, Iso.trans_hom,
          FiniteIsocrystal.hom_comp, FiniteIsocrystal.hom_hom_leftUnitor]
        exact TensorProduct.ext rfl
      rightUnitor_eq _ := by
        ext1
        simp only [forgetToFiniteIsocrystal_map_hom, hom_hom_rightUnitor, Iso.trans_hom,
          FiniteIsocrystal.hom_comp, FiniteIsocrystal.hom_hom_rightUnitor]
        exact TensorProduct.ext rfl }

/-- The forgetful functor to finite isocrystals is monoidal. -/
noncomputable instance : (forgetToFiniteIsocrystal (σ := σ) (c := c) (A := A) (B := B)).Monoidal :=
  Monoidal.fromInducedMonoidal _ _

/-- The braiding of `(φ, N)`-modules with a lattice is the symmetry `x ⊗ y ↦ y ⊗ x`. -/
noncomputable instance : BraidedCategory (PhiNLatticeModule.{u} σ c A B) :=
  .ofFaithful forgetToFiniteIsocrystal braiding fun M M' => by
    ext1
    simp only [FiniteIsocrystal.hom_comp, forgetToFiniteIsocrystal_map_hom, braiding,
      isoMk_hom_hom, FiniteIsocrystal.hom_hom_braiding]
    exact TensorProduct.ext' fun _ _ => rfl

@[simp]
theorem hom_hom_braiding (M M' : PhiNLatticeModule.{u} σ c A B) :
    (β_ M M').hom.hom = (TensorProduct.comm L M M').toLinearMap :=
  isoMk_hom_hom _ _ _ _

@[simp]
theorem hom_inv_braiding (M M' : PhiNLatticeModule.{u} σ c A B) :
    (β_ M M').inv.hom = (TensorProduct.comm L M M').symm.toLinearMap :=
  isoMk_inv_hom _ _ _ _

/-- The forgetful functor to finite isocrystals is braided. -/
noncomputable instance : (forgetToFiniteIsocrystal (σ := σ) (c := c) (A := A) (B := B)).Braided
    where

noncomputable instance : SymmetricCategory (PhiNLatticeModule.{u} σ c A B) :=
  .ofFaithful forgetToFiniteIsocrystal

/-- The unit comparison map `ε` of `TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal` is the
identity: the monoidal structure is induced with identity comparison isomorphisms. -/
@[simp]
theorem forgetToFiniteIsocrystal_ε :
    Functor.LaxMonoidal.ε (forgetToFiniteIsocrystal (σ := σ) (c := c) (A := A) (B := B)) =
      𝟙 (𝟙_ (FiniteIsocrystal.{u} σ)) := (rfl)

/-- The counit comparison map `η` of `TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal` is the
identity. -/
@[simp]
theorem forgetToFiniteIsocrystal_η :
    Functor.OplaxMonoidal.η (forgetToFiniteIsocrystal (σ := σ) (c := c) (A := A) (B := B)) =
      𝟙 (𝟙_ (FiniteIsocrystal.{u} σ)) := (rfl)

/-- The tensor comparison map `μ` of `TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal` is the
identity. -/
@[simp]
theorem forgetToFiniteIsocrystal_μ (M M' : PhiNLatticeModule.{u} σ c A B) :
    Functor.LaxMonoidal.μ forgetToFiniteIsocrystal M M' =
      𝟙 (forgetToFiniteIsocrystal.obj M ⊗ forgetToFiniteIsocrystal.obj M') := (rfl)

/-- The cotensor comparison map `δ` of `TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal` is
the identity. -/
@[simp]
theorem forgetToFiniteIsocrystal_δ (M M' : PhiNLatticeModule.{u} σ c A B) :
    Functor.OplaxMonoidal.δ forgetToFiniteIsocrystal M M' =
      𝟙 (forgetToFiniteIsocrystal.obj M ⊗ forgetToFiniteIsocrystal.obj M') := (rfl)

end Monoidal

end PhiNLatticeModule

end TauCeti
