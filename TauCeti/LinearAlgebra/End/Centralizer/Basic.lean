/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Algebra.Tower

/-!
# Endomorphisms commuting with a subalgebra

For an `R`-algebra `A` acting compatibly on an `R`-module `M`, commuting with the scalar actions
of `A` is equivalent to `A`-linearity: `TauCeti.centralizerRangeLsmulAlgEquivEnd` identifies the
centralizer of `Set.range (Algebra.lsmul R R M)` with `Module.End A M`, and
`TauCeti.mem_centralizer_range_lsmul_iff` states the membership criterion.

When `s` generates `A`, `TauCeti.centralizerLsmulAlgEquivEnd` deduces the corresponding
equivalence for `Algebra.lsmul R R M '' s` from `AlgHom.centralizer_image_of_adjoin_eq_top`.
Specializing to a subalgebra `A` of `Module.End K N` identifies its centralizer with
`Module.End A N` (`Subalgebra.centralizerEndAlgEquivEnd`); in particular, restricting scalars sends
every `A`-linear endomorphism into the centralizer of `A`
(`Subalgebra.restrictScalars_mem_centralizer`). All results use only semiring scalars and an
additive commutative monoid, independently of semisimplicity or finiteness assumptions.
-/

public section

namespace TauCeti

section Range

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The centralizer of the scalar actions of an `R`-algebra `A` on a module `M` is the
`R`-algebra of `A`-linear endomorphisms of `M`. -/
def centralizerRangeLsmulAlgEquivEnd :
    Subalgebra.centralizer R (Set.range (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)) ≃ₐ[R]
      Module.End A M where
  toFun f :=
    { toFun := f.val
      map_add' := f.val.map_add
      map_smul' a x := by
        simpa only [mul_apply_eq_comp, Algebra.lsmul_apply, RingHom.id_apply] using
          (congrArg (fun g : Module.End R M => g x)
            ((Subalgebra.mem_centralizer_iff R).1 f.property _ ⟨a, rfl⟩)).symm }
  invFun f := ⟨f.restrictScalars R, (Subalgebra.mem_centralizer_iff R).2 <| by
    rintro _ ⟨a, rfl⟩
    ext x
    simp only [mul_apply_eq_comp, Algebra.lsmul_apply, LinearMap.coe_restrictScalars,
      f.map_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

variable {R A M}

/-- The centralizer equivalence preserves the underlying function. -/
@[simp]
theorem centralizerRangeLsmulAlgEquivEnd_apply
    (f : Subalgebra.centralizer R (Set.range (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)))
    (x : M) :
    centralizerRangeLsmulAlgEquivEnd R A M f x = f.val x := (rfl)

variable (R) in
/-- The inverse centralizer equivalence restricts scalars. -/
@[simp]
theorem centralizerRangeLsmulAlgEquivEnd_symm_apply (f : Module.End A M) :
    ((centralizerRangeLsmulAlgEquivEnd R A M).symm f).val = f.restrictScalars R := (rfl)

/-- An `R`-linear endomorphism of `M` commutes with the scalar actions of `A` exactly when it is
`A`-linear. -/
theorem mem_centralizer_range_lsmul_iff {f : Module.End R M} :
    f ∈ Subalgebra.centralizer R (Set.range (Algebra.lsmul R R M : A →ₐ[R] Module.End R M)) ↔
      ∀ (a : A) (x : M), f (a • x) = a • f x := by
  simp only [Subalgebra.mem_centralizer_iff, Set.forall_mem_range, LinearMap.ext_iff,
    mul_apply_eq_comp, Algebra.lsmul_coe]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm

end Range

section Generators

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- If `s` generates `A`, the centralizer of its scalar actions is the algebra of
`A`-linear endomorphisms. -/
def centralizerLsmulAlgEquivEnd (s : Set A) (hs : Algebra.adjoin R s = ⊤) :
    Subalgebra.centralizer R (Algebra.lsmul R R M '' s) ≃ₐ[R] Module.End A M :=
  (Subalgebra.equivOfEq _ _
    (AlgHom.centralizer_image_of_adjoin_eq_top (Algebra.lsmul R R M) hs)).trans
    (centralizerRangeLsmulAlgEquivEnd R A M)

/-- The centralizer equivalence preserves the underlying function. -/
@[simp]
theorem centralizerLsmulAlgEquivEnd_apply (s : Set A) (hs : Algebra.adjoin R s = ⊤)
    (f : Subalgebra.centralizer R (Algebra.lsmul R R M '' s)) (x : M) :
    centralizerLsmulAlgEquivEnd s hs f x = f.val x := by
  simp [centralizerLsmulAlgEquivEnd]

/-- The inverse centralizer equivalence restricts scalars. -/
@[simp]
theorem centralizerLsmulAlgEquivEnd_symm_apply (s : Set A) (hs : Algebra.adjoin R s = ⊤)
    (f : Module.End A M) :
    ((centralizerLsmulAlgEquivEnd s hs).symm f).val = f.restrictScalars R := by
  simp [centralizerLsmulAlgEquivEnd]

end Generators

end TauCeti

namespace Subalgebra

variable {K N : Type*} [CommSemiring K] [AddCommMonoid N] [Module K N]

/-- The centralizer of a subalgebra `A` of `Module.End K N` is the `K`-algebra of `A`-linear
endomorphisms of `N`. -/
def centralizerEndAlgEquivEnd (A : Subalgebra K (Module.End K N)) :
    centralizer K (A : Set (Module.End K N)) ≃ₐ[K] Module.End A N :=
  (equivOfEq _ _ (congrArg (centralizer K) (by
    rw [← AlgHom.coe_range, A.lsmul_eq_val, range_val]))).trans
    (TauCeti.centralizerRangeLsmulAlgEquivEnd K A N)

/-- The centralizer equivalence preserves the underlying endomorphism. -/
@[simp]
theorem centralizerEndAlgEquivEnd_apply (A : Subalgebra K (Module.End K N))
    (f : centralizer K (A : Set (Module.End K N))) (x : N) :
    A.centralizerEndAlgEquivEnd f x = f.val x := by
  simp [centralizerEndAlgEquivEnd]

/-- The inverse centralizer equivalence restricts scalars to `K`. -/
@[simp]
theorem centralizerEndAlgEquivEnd_symm_apply (A : Subalgebra K (Module.End K N))
    (g : Module.End A N) :
    (A.centralizerEndAlgEquivEnd.symm g).val = g.restrictScalars K := by
  simp [centralizerEndAlgEquivEnd]

/-- An endomorphism linear over a subalgebra of `Module.End K N` lies in its centralizer after
restricting scalars to `K`. -/
theorem restrictScalars_mem_centralizer (A : Subalgebra K (Module.End K N))
    (g : Module.End A N) :
    g.restrictScalars K ∈ centralizer K (A : Set (Module.End K N)) :=
  A.centralizerEndAlgEquivEnd_symm_apply g ▸ (A.centralizerEndAlgEquivEnd.symm g).property

end Subalgebra
