/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Freeness and projectivity of a monoid algebra under a coefficient extension

For a coefficient extension, the monoid algebra over the larger ring is a
module over the monoid algebra over the smaller ring through the
coefficient-extension map `MonoidAlgebra.mapRingHom`. When the larger ring is
free over the smaller one, this module is free: placing a basis of the larger
ring at the identity of the monoid gives a basis of the monoid algebra. When
the larger ring is only projective over the smaller one, this module is
projective: a coefficientwise splitting of the larger ring over the smaller
one extends to a splitting of the monoid algebra, by
`Module.Projective.of_split`.

## Main results

* `Module.Basis.mapRingHomMonoidAlgebra`: the basis of the monoid algebra
  over the smaller monoid algebra obtained from a basis of the coefficient
  ring, with `Module.Basis.mapRingHomMonoidAlgebra_apply` for its vectors
  and `Module.Basis.mapRingHomMonoidAlgebra_repr_apply` for its
  coordinates.
* `TauCeti.MonoidAlgebra.moduleFree_mapRingHom_monoidAlgebra`: freeness of
  the monoid algebra under a coefficient extension with free coefficients.
* `TauCeti.MonoidAlgebra.moduleProjective_mapRingHom_monoidAlgebra`:
  projectivity of the monoid algebra under a coefficient extension when the
  coefficients are projective.
-/

public section

open scoped MonoidAlgebra

section Semiring

variable {k K G ι : Type*} [CommSemiring k] [Semiring K] [Algebra k K] [Monoid G]

namespace MonoidAlgebra

/-- The coefficient at `g` of a scalar multiple of `single 1 c` under the
coefficient-extension module structure is the coefficient of the scalar at
`g`, acting on `c` in `K`. -/
theorem coeff_smul_single_one (a : MonoidAlgebra k G) (c : K) (g : G) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    ((a • MonoidAlgebra.single 1 c : MonoidAlgebra K G).coeff g)
      = a.coeff g • c := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  classical
  rw [RingHom.toModule_smul, MonoidAlgebra.coeff_mul_single_one,
    MonoidAlgebra.coeff_mapRingHom, Algebra.smul_def]

/-- The coefficient at `g` of a finset sum of scalar multiples of elements
`single 1 (b j)` under the coefficient-extension module structure is the sum
of the coefficients of the scalars at `g`, acting on the `b j` in `K`. -/
theorem coeff_sum_smul_single_one (s : Finset ι) (f : ι → MonoidAlgebra k G)
    (b : ι → K) (g : G) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    ((∑ j ∈ s, f j • MonoidAlgebra.single 1 (b j) : MonoidAlgebra K G).coeff g)
      = ∑ j ∈ s, (f j).coeff g • b j := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  simp [MonoidAlgebra.coeff_sum, sum_apply,
    MonoidAlgebra.coeff_smul_single_one]

/-- The coefficientwise `k`-linear map underlying `coeffSplit`: an element
of `K[G]` is sent to the finitely supported family whose `c`-component is
the sum, over the group elements `g`, of the `c`-component of `s` applied
to the `g`-coefficient, placed at `g` in `k[G]`. -/
private noncomputable def coeffSplitFun (s : K →ₗ[k] (K →₀ k)) :
    MonoidAlgebra K G →ₗ[k] (K →₀ MonoidAlgebra k G) :=
  ((Finsupp.lsum k) fun g ↦ (Finsupp.mapRange.linearMap
      (MonoidAlgebra.lsingle (R := k) (S := k) g)).comp s).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The coefficientwise map `coeffSplitFun s` sends the monomial
`single g c` to the image of `s c` under `single g` on coefficients. -/
private theorem coeffSplitFun_single (s : K →ₗ[k] (K →₀ k)) (g : G) (c : K) :
    coeffSplitFun s (MonoidAlgebra.single g c)
      = (s c).mapRange (MonoidAlgebra.lsingle (R := k) (S := k) g) (by simp) := by
  simp [coeffSplitFun, Finsupp.mapRange.linearMap_apply,
    MonoidAlgebra.coeff_single]

end MonoidAlgebra

namespace Module.Basis

/-- The family obtained by placing a basis of `K` over `k` at the identity of
`G` is linearly independent over `k[G]` under the coefficient-extension module
structure on `K[G]`. -/
private theorem linearIndependent_single_one (b : Module.Basis ι k K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    LinearIndependent (MonoidAlgebra k G)
      (fun i ↦ MonoidAlgebra.single 1 (b i) : ι → MonoidAlgebra K G) := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  classical
  rw [linearIndependent_iff'ₛ]
  intro s f g hg i hi
  have hcoeff : ∀ g₀ : G, ∑ j ∈ s, (f j).coeff g₀ • b j
      = ∑ j ∈ s, (g j).coeff g₀ • b j := fun g₀ ↦
    by simpa [← MonoidAlgebra.coeff_sum_smul_single_one] using
      congrArg (·.coeff g₀) hg
  have hzero : ∀ g₀ : G, (f i).coeff g₀ = (g i).coeff g₀ := fun g₀ ↦
    (linearIndependent_iff'ₛ.mp b.linearIndependent) s
      (fun j ↦ (f j).coeff g₀) (fun j ↦ (g j).coeff g₀) (hcoeff g₀) i hi
  ext g₀
  simp [hzero g₀]

/-- Every element of `K` placed at the identity of `G` lies in the
`k[G]`-span of the family obtained from a basis of `K` over `k`. -/
private theorem single_one_mem_span_single_one (b : Module.Basis ι k K) (c : K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    (MonoidAlgebra.single 1 c : MonoidAlgebra K G) ∈ Submodule.span
      (MonoidAlgebra k G)
      (Set.range fun i ↦ MonoidAlgebra.single 1 (b i) : Set (MonoidAlgebra K G)) := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  have hc : c ∈ Submodule.span k (Set.range b) := by
    rw [b.span_eq]; exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨i, rfl⟩ := hc
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [MonoidAlgebra.single_add]
    exact Submodule.add_mem _ hx hy
  | smul r c _ hc =>
    have hstep : (MonoidAlgebra.single 1 (r • c) : MonoidAlgebra K G)
        = (MonoidAlgebra.single 1 r : MonoidAlgebra k G) •
          MonoidAlgebra.single 1 c := by
      simp [RingHom.toModule_smul, Algebra.smul_def]
    rw [hstep]
    exact Submodule.smul_mem _ _ hc

/-- The family obtained by placing a basis of `K` over `k` at the identity of
`G` spans `K[G]` over `k[G]` under the coefficient-extension module structure. -/
private theorem span_single_one (b : Module.Basis ι k K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Submodule.span (MonoidAlgebra k G)
        (Set.range fun i ↦ MonoidAlgebra.single 1 (b i) : Set (MonoidAlgebra K G))
      = ⊤ := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  rw [Submodule.eq_top_iff']
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single g c =>
    have hstep : MonoidAlgebra.single g c
        = (MonoidAlgebra.single g 1 : MonoidAlgebra k G) •
          MonoidAlgebra.single 1 c := by
      simp [RingHom.toModule_smul]
    rw [hstep]
    exact Submodule.smul_mem _ _ (b.single_one_mem_span_single_one c)

/-- **The basis of a monoid algebra under a coefficient extension.** A basis
of `K` over `k`, placed at the identity of `G`, is a basis of `K[G]` over
`k[G]` for the module structure induced by the coefficient-extension map
`MonoidAlgebra.mapRingHom G (algebraMap k K)`. -/
noncomputable def mapRingHomMonoidAlgebra (b : Module.Basis ι k K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Basis ι (MonoidAlgebra k G) (MonoidAlgebra K G) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  Module.Basis.mk b.linearIndependent_single_one b.span_single_one.ge

/-- The basis vectors of `Module.Basis.mapRingHomMonoidAlgebra` are the
elements of the original basis placed at the identity of `G`. -/
@[simp]
theorem mapRingHomMonoidAlgebra_apply (b : Module.Basis ι k K) (i : ι) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    (b.mapRingHomMonoidAlgebra i : MonoidAlgebra K G)
      = MonoidAlgebra.single 1 (b i) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  Module.Basis.mk_apply _ _ _

/-- The coordinates of an element of `K[G]` in
`Module.Basis.mapRingHomMonoidAlgebra` are computed coefficientwise: the
`g`-coefficient of the `i`-th coordinate is the `i`-th coordinate of the
`g`-coefficient in `K`. -/
@[simp]
theorem mapRingHomMonoidAlgebra_repr_apply (b : Module.Basis ι k K)
    (x : MonoidAlgebra K G) (i : ι) (g : G) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    ((b.mapRingHomMonoidAlgebra.repr x) i).coeff g = b.repr (x.coeff g) i := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  classical
  have hx := b.mapRingHomMonoidAlgebra.linearCombination_repr x
  have hcoeff := congrArg (fun y : MonoidAlgebra K G ↦ y.coeff g) hx
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcoeff
  simp only [Module.Basis.mapRingHomMonoidAlgebra_apply] at hcoeff
  rw [MonoidAlgebra.coeff_sum_smul_single_one] at hcoeff
  have hsum : x.coeff g = Finsupp.linearCombination k b
      ((Finsupp.mapRange.linearMap ((FunLike.evalLinearMap _ _ g).comp
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
        (b.mapRingHomMonoidAlgebra.repr x)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.sum_mapRange_index (fun j ↦ zero_smul k (b j))]
    exact hcoeff.symm
  rw [hsum, b.repr_linearCombination, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, LinearMap.comp_apply, FunLike.evalLinearMap_apply]
  simp [MonoidAlgebra.coeffLinearEquiv_apply]

end Module.Basis

namespace TauCeti.MonoidAlgebra

/-- The coefficient-extension linear combination of the coefficientwise
image of a finitely supported function under `single g` is `single g` of the
`k`-linear combination of the original function. -/
private theorem linearCombination_mapRange_lsingle (w : K →₀ k) (g : G) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Finsupp.linearCombination (MonoidAlgebra k G)
        (fun c : K ↦ MonoidAlgebra.single 1 c)
        (w.mapRange (MonoidAlgebra.lsingle (R := k) (S := k) g) (by simp))
      = MonoidAlgebra.single g (Finsupp.linearCombination k id w) := by
  let := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ =>
    have hadd : (w₁ + w₂).mapRange (MonoidAlgebra.lsingle (R := k) (S := k) g)
          (by simp) = w₁.mapRange (MonoidAlgebra.lsingle (R := k) (S := k) g)
          (by simp) + w₂.mapRange (MonoidAlgebra.lsingle (R := k) (S := k) g)
          (by simp) := Finsupp.mapRange_add' w₁ w₂
    rw [hadd, map_add, h₁, h₂, ← MonoidAlgebra.single_add, ← map_add]
  | single i t =>
    simp [Finsupp.mapRange_single, Finsupp.linearCombination_single,
      RingHom.toModule_smul, MonoidAlgebra.mapRingHom_single,
      MonoidAlgebra.single_mul_single, Algebra.smul_def,
      MonoidAlgebra.lsingle_apply]

/-- **Freeness of a monoid algebra under a coefficient extension.** If `K` is
free over `k`, then `K[G]` is free over `k[G]` for the module structure
induced by the coefficient-extension map. -/
theorem moduleFree_mapRingHom_monoidAlgebra [Module.Free k K] :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Free (MonoidAlgebra k G) (MonoidAlgebra K G) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  Module.Free.of_basis (Module.Free.chooseBasis k K).mapRingHomMonoidAlgebra

/-- The coefficientwise splitting of `K[G]` over `k[G]` obtained from a
`k`-linear splitting `s` of `K` over `k`: the `k`-linear map
`MonoidAlgebra.coeffSplitFun s` with its `k[G]`-linearity, which is the
coefficient computation for a product of two monomials. -/
private noncomputable def coeffSplit (s : K →ₗ[k] (K →₀ k)) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    MonoidAlgebra K G →ₗ[MonoidAlgebra k G] (K →₀ MonoidAlgebra k G) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  { toFun := fun x ↦ MonoidAlgebra.coeffSplitFun s x
    map_add' := fun x y ↦ map_add (MonoidAlgebra.coeffSplitFun s) x y
    map_smul' := by
      intro a x
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => simp [add_smul, map_add, ha₁, ha₂]
      | single g₁ a₁ =>
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x₁ x₂ hx₁ hx₂ => simp [map_add, smul_add, hx₁, hx₂]
        | single g₂ c =>
          have hsmul : (MonoidAlgebra.single g₁ a₁ : MonoidAlgebra k G) •
              (MonoidAlgebra.single g₂ c : MonoidAlgebra K G)
              = MonoidAlgebra.single (g₁ * g₂) (algebraMap k K a₁ * c) := by
            rw [RingHom.toModule_smul]; simp [MonoidAlgebra.single_mul_single]
          have hsc : s (algebraMap k K a₁ * c) = a₁ • s c := by
            rw [← Algebra.smul_def]; exact map_smul s a₁ c
          rw [hsmul, MonoidAlgebra.coeffSplitFun_single, MonoidAlgebra.coeffSplitFun_single, hsc]
          ext c'
          simp [Finsupp.mapRange_apply, smul_apply, smul_eq_mul,
            MonoidAlgebra.single_mul_single, MonoidAlgebra.lsingle_apply] }

/-- The coefficientwise splitting `coeffSplit s` sends the monomial
`single g c` to the image of `s c` under `single g` on coefficients. -/
@[simp]
private theorem coeffSplit_single (s : K →ₗ[k] (K →₀ k)) (g : G) (c : K) :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    coeffSplit s (MonoidAlgebra.single g c)
      = (s c).mapRange (MonoidAlgebra.lsingle (R := k) (S := k) g) (by simp) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  MonoidAlgebra.coeffSplitFun_single s g c

/-- **Projectivity of a monoid algebra under a coefficient extension.** If
`K` is projective over `k`, then `K[G]` is projective over `k[G]` for the
module structure induced by the coefficient-extension map
`MonoidAlgebra.mapRingHom G (algebraMap k K)`. -/
theorem moduleProjective_mapRingHom_monoidAlgebra [Module.Projective k K] :
    letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
    Module.Projective (MonoidAlgebra k G) (MonoidAlgebra K G) :=
  letI := (MonoidAlgebra.mapRingHom G (algebraMap k K)).toModule
  by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := k) (P := K)
  refine Module.Projective.of_split (coeffSplit s)
    (Finsupp.linearCombination (MonoidAlgebra k G)
      (fun c : K ↦ MonoidAlgebra.single 1 c)) ?_
  rw [LinearMap.ext_iff]
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g c =>
    rw [LinearMap.comp_apply, coeffSplit_single, linearCombination_mapRange_lsingle,
      hs c, LinearMap.id_apply]

end TauCeti.MonoidAlgebra

end Semiring

