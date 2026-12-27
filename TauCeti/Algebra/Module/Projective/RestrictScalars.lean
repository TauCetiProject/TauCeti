/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Changing scalars on projective modules

If multiplication by an element of a ring extension splits over the smaller ring on the
extension itself, it also splits on every projective module over the extension. In particular,
a central monic polynomial acts by a split injection over the coefficient ring on every projective
polynomial module. This is the splitting input for descending projectivity from a polynomial
ring in the presence of a monic annihilator.

Projectivity also descends along surjective scalar maps, without assuming commutativity:
if the `R`-action on an `S`-module factors through a surjection `R → S`, a splitting over
`R` is automatically `S`-linear.

Projectivity descends along an algebra `S` over `R` that has an `R`-linear retraction `S → R`:
if `S ⊗[R] M` is projective over `S`, then `M` is projective over `R`. No flatness is needed.

An `R`-algebra `S` which is projective over `R` is projective for the module structure given by
`algebraMap R S` (`RingHom.projective_toModule_algebraMap`).

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, proof of Lemma 4.18.
-/

public section

open scoped TensorProduct

namespace Module.Projective

/-- Let `S` be an algebra over `R` with an `R`-linear map `r : S → R` such that `r 1 = 1`. If
`S ⊗[R] M` is a projective `S`-module, then `M` is a projective `R`-module. The algebra `S` need
not be flat over `R`, and `M` need not be finite. -/
theorem of_projective_tensorProduct_of_retraction {R S M : Type*} [CommSemiring R]
    [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M] (h : ∃ r : S →ₗ[R] R, r 1 = 1)
    [Module.Projective S (S ⊗[R] M)] : Module.Projective R M := by
  obtain ⟨r, hr⟩ := h
  refine .of_lifting_property'' fun q hq ↦ ?_
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (q.baseChange S) LinearMap.id
    (q.baseChange_surjective S hq)
  refine ⟨(TensorProduct.lid R (M →₀ R)).toLinearMap ∘ₗ r.rTensor (M →₀ R) ∘ₗ
    t.restrictScalars R ∘ₗ TensorProduct.mk R S M 1, LinearMap.ext fun m ↦ ?_⟩
  have h : q.lTensor S (t (1 ⊗ₜ m)) = 1 ⊗ₜ m := by
    rw [← LinearMap.baseChange_eq_lTensor]
    exact LinearMap.congr_fun ht (1 ⊗ₜ m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, LinearMap.id_apply, ← LinearMap.lid_lTensor_apply,
    LinearMap.lTensor_rTensor_comm, h]
  simp [hr]

section

variable {R S P : Type*} [Semiring R] [Semiring S] [Module R S] [IsScalarTower R S S]
  [AddCommMonoid P] [Module S P] [Module R P] [IsScalarTower R S P]

/-- A scalar whose multiplication on `S` admits an `R`-linear left inverse also has an
`R`-linear left inverse on every projective `S`-module. Neither ring need be commutative. -/
theorem exists_leftInverse_smul [Projective S P] (s : S) (l : S →ₗ[R] S)
    (hl : ∀ a : S, l (s * a) = a) :
    ∃ r : P →ₗ[R] P, ∀ x : P, r (s • x) = x := by
  obtain ⟨i, hi⟩ := (Module.projective_def' (R := S) (P := P)).mp inferInstance
  let π := Finsupp.linearCombination S (id : P → P)
  let L : (P →₀ S) →ₗ[R] P →₀ S := Finsupp.mapRange.linearMap l
  refine ⟨(π.restrictScalars R).comp (L.comp (i.restrictScalars R)), fun x => ?_⟩
  have hL (v : P →₀ S) : L (s • v) = v := by
    ext a
    exact hl (v a)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, hL]
  exact LinearMap.congr_fun hi x

/-- Projectivity descends along a surjective scalar map. In particular, an `R`-projective
module whose action factors through a quotient semiring `S` is projective over `S`.
Surjectivity is expressed using the scalar action on the unit of `S`. -/
theorem of_surjective_smul [Projective R P]
    (h : Function.Surjective (fun r : R => r • (1 : S))) : Projective S P := by
  apply Module.Projective.of_lifting_property''
  intro π hπ
  obtain ⟨i, hi⟩ := Module.projective_lifting_property (π.restrictScalars R)
    (LinearMap.id : P →ₗ[R] P) hπ
  let j : P →ₗ[S] P →₀ S :=
    { toFun := i
      map_add' := i.map_add
      map_smul' := fun s x => by
        obtain ⟨r, rfl⟩ := h s
        simpa only [RingHom.id_apply, smul_assoc, one_smul] using i.map_smul r x }
  exact ⟨j, LinearMap.ext fun x => LinearMap.congr_fun hi x⟩

end

/-- A module restricted along a surjective semiring homomorphism is projective over the
codomain whenever it is projective over the domain. Neither semiring need be commutative. -/
theorem of_compHom_surjective {R S M : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module S M] (f : R →+* S) (hf : Function.Surjective f)
    (h : letI := Module.compHom M f; Module.Projective R M) : Module.Projective S M := by
  let _ : Module R S := Module.compHom S f
  let _ : Module R M := Module.compHom M f
  let _ : IsScalarTower R S S := ⟨fun r x y => mul_assoc (f r) x y⟩
  let _ : IsScalarTower R S M := ⟨fun r x y => mul_smul (f r) x y⟩
  apply of_surjective_smul (R := R)
  intro s
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨r, mul_one (f r)⟩

end Module.Projective

/-- An `R`-algebra `S` which is projective over `R` is projective for the module structure given by
`algebraMap R S`. -/
theorem RingHom.projective_toModule_algebraMap (R S : Type*) [CommSemiring R] [Semiring S]
    [Algebra R S] [Module.Projective R S] :
    letI := (algebraMap R S).toModule; Module.Projective R S := by
  rwa [Module.ext' (algebraMap R S).toModule Algebra.toModule fun r s ↦ (Algebra.smul_def r s).symm]
