/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Idempotents

/-!
# Coordinatewise linear and semilinear maps

A semilinear map `f : M →ₛₗ[σ] N` acts on function spaces by applying `f` at each coordinate
(`LinearMap.compLeftSemilinear`).

For a family of linear maps `f i : M i → N i`, the coordinatewise map
`LinearMap.piMap f : (∀ i, M i) → (∀ i, N i)` acts on each coordinate separately. Its kernel and
its range are therefore the products of the kernels and of the ranges of the `f i`
(`LinearMap.ker_piMap`, `LinearMap.range_piMap`), and it maps a product of submodules onto the
product of their images (`LinearMap.piMap_map_pi`). This gives the kernel splitting
`ker (piMap f) ≃ ∀ i, ker (f i)` (`LinearMap.kerPiMapEquiv`) and, over a ring, the cokernel
splitting `(∀ i, N i) ⧸ range (piMap f) ≃ ∀ i, N i ⧸ range (f i)` (`LinearMap.cokerPiMapEquiv`),
for any index type. In particular a finite family of maps with finite kernels and cokernels has a
coordinatewise map with finite kernel and cokernel, and when these are free their ranks add
(`LinearMap.finrank_ker_piMap`, `LinearMap.finrank_quotient_range_piMap`).

A family of linear equivalences assembled coordinatewise is the coordinatewise map of the family
(`LinearEquiv.toLinearMap_piCongrRight`). Read as a map over a smaller ring of scalars, it
carries a product of submodules onto the product of their images
(`LinearEquiv.restrictScalars_piCongrRight_map_pi`). Multiplication by a scalar on the product
is the coordinatewise map of the multiplications on the factors
(`LinearMap.lsmul_restrictScalars_piMap`).

These are the finite-family analogues of the kernel and cokernel of a direct sum
`LinearMap.prodMap`, and they compute the determinant line of a coordinatewise map of Fredholm
operators.

The endomorphisms `single i ∘ proj i` of a finite product `∀ i, M i`, which keep one coordinate
and kill the others, form a complete family of orthogonal idempotents
(`LinearMap.completeOrthogonalIdempotents_single_comp_proj`), and coordinatewise maps intertwine
them (`LinearMap.piMap_comp_single_comp_proj`, `LinearMap.commute_single_comp_proj_piMap`). They
split an endomorphism of the product into its block components `proj j ∘ f ∘ single i`; for a
coordinatewise map these are `f i` on the diagonal and zero elsewhere
(`LinearMap.proj_comp_piMap_comp_single_same`, `LinearMap.proj_comp_piMap_comp_single_ne`).

For a subalgebra `S` of `A`, the range of the coordinatewise inclusion `S^κ → A^κ` consists of the
vectors with entries in `S` (`Subalgebra.mem_range_compLeft_algebraLinearMap_iff`).
-/

public section

/-- The vectors in `A^κ` with entries in a subalgebra `S` are the image of `S^κ` under the
coordinatewise inclusion. -/
theorem Subalgebra.mem_range_compLeft_algebraLinearMap_iff {R A : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] {S : Subalgebra R A} {κ : Type*} {v : κ → A} :
    v ∈ LinearMap.range ((Algebra.linearMap S A).compLeft κ) ↔ ∀ i, v i ∈ S := by
  simp [LinearMap.range_compLeft, Submodule.mem_pi, Algebra.linearMap_apply,
    Subalgebra.algebraMap_apply]

namespace LinearMap

/-- Apply a semilinear map at each coordinate of a function, as in `LinearMap.compLeft`
for linear maps. -/
def compLeftSemilinear {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) (ι : Type*) : (ι → M) →ₛₗ[σ] (ι → N) where
  __ := f.toAddMonoidHom.compLeft ι
  toFun x i := f (x i)
  map_smul' a x := by
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, f.map_smulₛₗ]

/-- The coordinatewise semilinear map applies the original map to the selected coordinate. -/
@[simp]
theorem compLeftSemilinear_apply {R S M N ι : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) (x : ι → M) (i : ι) :
    f.compLeftSemilinear ι x i = f (x i) := (rfl)

section Semiring

variable {R : Type*} [Semiring R] {ι : Type*} {M N : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  (f : ∀ i, M i →ₗ[R] N i)

theorem mem_ker_piMap {x : ∀ i, M i} : x ∈ ker (piMap f) ↔ ∀ i, x i ∈ ker (f i) := by
  simp [funext_iff, Pi.map_apply]

/-- The image of a product of submodules under a coordinatewise map is the product of the
images. -/
theorem piMap_map_pi (p : ∀ i, Submodule R (M i)) :
    (Submodule.pi Set.univ p).map (piMap f) = Submodule.pi Set.univ fun i ↦ (p i).map (f i) :=
  SetLike.coe_injective <| by
    simpa only [Submodule.map_coe, coe_piMap, Submodule.coe_pi] using
      Set.piMap_image_univ_pi (fun i ↦ ⇑(f i)) fun i ↦ (p i : Set (M i))

/-- A family of linear equivalences, assembled coordinatewise into `LinearEquiv.piCongrRight` and
read as a linear map, is the coordinatewise map of the family. -/
theorem _root_.LinearEquiv.toLinearMap_piCongrRight (e : ∀ i, M i ≃ₗ[R] N i) :
    (LinearEquiv.piCongrRight e : (∀ i, M i) →ₗ[R] ∀ i, N i) =
      piMap fun i ↦ (e i : M i →ₗ[R] N i) :=
  (rfl)

/-- The kernel of a coordinatewise map is the product of the kernels. -/
@[simp]
theorem ker_piMap : ker (piMap f) = Submodule.pi Set.univ fun i ↦ ker (f i) := by
  ext x
  simp only [mem_ker_piMap, Submodule.mem_pi, Set.mem_univ, forall_const]

/-- The range of a coordinatewise map is the product of the ranges. -/
@[simp]
theorem range_piMap : range (piMap f) = Submodule.pi Set.univ fun i ↦ range (f i) :=
  SetLike.coe_injective <| by
    simpa only [coe_range, coe_piMap, Submodule.coe_pi] using Set.range_piMap fun i ↦ ⇑(f i)

/-- **The kernel of a coordinatewise map** is the product of the kernels of its components. -/
def kerPiMapEquiv : ker (piMap f) ≃ₗ[R] ∀ i, ker (f i) where
  toFun x i := ⟨x.val i, (mem_ker_piMap f).1 x.property i⟩
  invFun y := ⟨fun i ↦ y i, (mem_ker_piMap f).2 fun i ↦ (y i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_kerPiMapEquiv_apply (x : ker (piMap f)) (i : ι) :
    (kerPiMapEquiv f x i : M i) = (x : ∀ i, M i) i :=
  (rfl)

@[simp]
theorem coe_kerPiMapEquiv_symm_apply (y : ∀ i, ker (f i)) :
    ((kerPiMapEquiv f).symm y : ∀ i, M i) = fun i ↦ (y i : M i) :=
  (rfl)

instance [Finite ι] [∀ i, Module.Finite R (ker (f i))] : Module.Finite R (ker (piMap f)) :=
  Module.Finite.equiv (kerPiMapEquiv f).symm

/-- The kernel of a finite coordinatewise map has rank the sum of the ranks of the kernels of its
components. -/
@[simp]
theorem finrank_ker_piMap [Fintype ι] [StrongRankCondition R] [∀ i, Module.Free R (ker (f i))]
    [∀ i, Module.Finite R (ker (f i))] :
    Module.finrank R (ker (piMap f)) = ∑ i, Module.finrank R (ker (f i)) := by
  rw [(kerPiMapEquiv f).finrank_eq, Module.finrank_pi_fintype]

/-! ### Coordinate idempotents -/

/-- A coordinatewise map read at the coordinate `i` is its component `f i`. -/
@[simp]
theorem proj_comp_piMap (i : ι) : proj i ∘ₗ piMap f = f i ∘ₗ proj i :=
  (rfl)

/-- A coordinatewise map sends a family supported at `i` to a family supported at `i`. -/
@[simp]
theorem piMap_comp_single [DecidableEq ι] (i : ι) :
    piMap f ∘ₗ single R M i = single R N i ∘ₗ f i := by
  ext x : 1
  funext j
  exact Pi.apply_single (fun j ↦ ⇑(f j)) (fun j ↦ (f j).map_zero) i x j

/-- The diagonal component of a coordinatewise map at the coordinate `i` is `f i`. -/
theorem proj_comp_piMap_comp_single_same [DecidableEq ι] (i : ι) :
    proj i ∘ₗ piMap f ∘ₗ single R M i = f i := by
  rw [piMap_comp_single, ← comp_assoc, proj_comp_single_same, id_comp]

/-- A coordinatewise map has no component between distinct coordinates. -/
theorem proj_comp_piMap_comp_single_ne [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    proj j ∘ₗ piMap f ∘ₗ single R M i = 0 := by
  rw [piMap_comp_single, ← comp_assoc, proj_comp_single_ne R N j i h.symm, zero_comp]

/-- A coordinatewise map intertwines the coordinate idempotents `single i ∘ proj i` of its source
and of its target. -/
theorem piMap_comp_single_comp_proj [DecidableEq ι] (i : ι) :
    piMap f ∘ₗ single R M i ∘ₗ proj i = single R N i ∘ₗ proj i ∘ₗ piMap f := by
  rw [← comp_assoc, piMap_comp_single, proj_comp_piMap, comp_assoc]

variable (R M) in
/-- **The coordinate idempotents of a finite product.** The endomorphisms `single i ∘ proj i` of
`∀ i, M i`, which keep the `i`-th coordinate and kill the others, form a complete family of
orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_single_comp_proj [Fintype ι] [DecidableEq ι] :
    CompleteOrthogonalIdempotents
      fun i ↦ (single R M i ∘ₗ proj i : Module.End R (∀ i, M i)) := by
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun i j hij ↦ ?_, ?_⟩
  · simp only [Module.End.mul_eq_comp]
    rw [comp_assoc, ← comp_assoc (proj j) (single R M j) (proj i),
      proj_comp_single_ne R M i j hij, zero_comp, comp_zero]
  · refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sum_apply]
    simp only [comp_apply, proj_apply, single_apply, one_apply_eq_self]
    exact sum_single_apply M x

/-- A coordinatewise endomorphism commutes with the coordinate idempotents. -/
theorem commute_single_comp_proj_piMap [DecidableEq ι] (f : ∀ i, Module.End R (M i)) (i : ι) :
    Commute (single R M i ∘ₗ proj i : Module.End R (∀ i, M i)) (piMap f) :=
  ((piMap_comp_single_comp_proj f i).trans (comp_assoc _ _ _).symm).symm

end Semiring

section Ring

variable {R : Type*} [Ring R] {ι : Type*} {M N : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  (f : ∀ i, M i →ₗ[R] N i)

/-- **The cokernel of a coordinatewise map** is the product of the cokernels of its components:
the class of `y` goes to the family of the classes of the `y i` (`LinearMap.cokerPiMapEquiv_mk`). -/
noncomputable def cokerPiMapEquiv : ((∀ i, N i) ⧸ range (piMap f)) ≃ₗ[R] ∀ i, N i ⧸ range (f i) :=
  Submodule.quotEquivOfEq _ _ (by simp only [range_piMap, ker_piMap, Submodule.ker_mkQ]) ≪≫ₗ
    (piMap fun i ↦ (range (f i)).mkQ).quotKerEquivOfSurjective
      (by simpa using Function.Surjective.piMap fun i ↦ (range (f i)).mkQ_surjective)

@[simp]
theorem cokerPiMapEquiv_mk (y : ∀ i, N i) :
    cokerPiMapEquiv f (Submodule.Quotient.mk y) = fun i ↦ Submodule.Quotient.mk (y i) := by
  funext i
  simp [cokerPiMapEquiv]

@[simp]
theorem cokerPiMapEquiv_symm_apply (y : ∀ i, N i) :
    (cokerPiMapEquiv f).symm (fun i ↦ Submodule.Quotient.mk (y i)) = Submodule.Quotient.mk y := by
  rw [LinearEquiv.symm_apply_eq, cokerPiMapEquiv_mk]

instance [Finite ι] [∀ i, Module.Finite R (N i ⧸ range (f i))] :
    Module.Finite R ((∀ i, N i) ⧸ range (piMap f)) :=
  Module.Finite.equiv (cokerPiMapEquiv f).symm

/-- The cokernel of a finite coordinatewise map has rank the sum of the ranks of the cokernels of
its components. -/
@[simp]
theorem finrank_quotient_range_piMap [Fintype ι] [StrongRankCondition R]
    [∀ i, Module.Free R (N i ⧸ range (f i))] [∀ i, Module.Finite R (N i ⧸ range (f i))] :
    Module.finrank R ((∀ i, N i) ⧸ range (piMap f)) =
      ∑ i, Module.finrank R (N i ⧸ range (f i)) := by
  rw [(cokerPiMapEquiv f).finrank_eq, Module.finrank_pi_fintype]

end Ring

section RestrictScalars

variable {R S : Type*} [Semiring R] [Semiring S] [SMul R S] {ι : Type*} {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module S (M i)]
  [∀ i, IsScalarTower R S (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  [∀ i, Module S (N i)] [∀ i, IsScalarTower R S (N i)]

/-- A family of `S`-linear equivalences, assembled coordinatewise and read as an `R`-linear map,
carries a product of `R`-submodules onto the product of their images. -/
theorem _root_.LinearEquiv.restrictScalars_piCongrRight_map_pi (e : ∀ i, M i ≃ₗ[S] N i)
    (p : ∀ i, Submodule R (M i)) :
    (Submodule.pi Set.univ p).map
        ((LinearEquiv.piCongrRight e : (∀ i, M i) →ₗ[S] ∀ i, N i).restrictScalars R) =
      Submodule.pi Set.univ fun i ↦ (p i).map ((e i : M i →ₗ[S] N i).restrictScalars R) := by
  rw [LinearEquiv.toLinearMap_piCongrRight]
  exact piMap_map_pi (fun i ↦ (e i : M i →ₗ[S] N i).restrictScalars R) p

end RestrictScalars

section Lsmul

variable {R S : Type*} [Semiring R] [CommSemiring S] [SMul R S] {ι : Type*} {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module S (M i)]
  [∀ i, IsScalarTower R S (M i)]

/-- **Multiplication by a scalar on a product of a family of modules is carried out
coordinatewise.** Read as an `R`-linear map, multiplication by `c : S` on `∀ i, M i` is the
coordinatewise map of the multiplications by `c` on the factors. -/
theorem lsmul_restrictScalars_piMap (c : S) :
    (lsmul S (∀ i, M i) c).restrictScalars R = piMap fun i ↦ (lsmul S (M i) c).restrictScalars R :=
  (rfl)

end Lsmul

end LinearMap
