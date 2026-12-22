/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Group.Coset
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Closed conditions on the kernel of a finite flat homomorphism are tested at torsion points

Let `ψ : A ⟶ B` be a homomorphism of group schemes over a ring `V` whose underlying morphism is
finite and flat, and let `K ⊇ V` be an algebraically closed field of characteristic zero. The
kernel of `ψ` is `Spec S` for a finite flat `V`-algebra `S`; its `K`-points are finitely many, so
each has finite order. A closed condition on the kernel, given by a morphism `r` from `A` and a
closed immersion `j : Z ⟶ Y`, is cut out on `Spec S` by an ideal `I`; if it holds at every
`K`-point of finite order then `I` vanishes at every `V`-algebra map `S ⟶ K`, so `I = 0` by
Cartier's theorem for cosets (`TauCeti.AlgebraicGeometry.exists_algHom_apply_ne_zero_of_coset`),
and the condition holds at every point of the kernel, with values in any scheme over `V`.

## Main results

* `TauCeti.AlgebraicGeometry.exists_spec_kernel_of_isFinite`: the points of `A` killed by a
  finite morphism `ψ` to a monoid object are those of `Spec S` for a finite `V`-algebra `S`, flat
  if `ψ` is flat.
* `TauCeti.AlgebraicGeometry.exists_comp_eq_comp_of_forall_isOfFinOrder_of_kernel`: a closed
  condition that holds at the `K`-points of finite order of a kernel given as `Spec S`, with `S`
  finite and flat, holds at every point of the kernel.
* `TauCeti.AlgebraicGeometry.exists_comp_eq_comp_of_forall_isOfFinOrder`: the same for the
  kernel of a finite flat homomorphism.

## References

* `TauCeti.AlgebraicGeometry.exists_comp_eq_comp_of_forall_isOfFinOrder` is adapted from
  `New.Variety.ker_factors_of_points` in `src/Lib/Shimura/CongruenceRelation/KernelReduction.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0), stated there for a valuation subring of `ℂ`, commutative group schemes and a
  separated target.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {V : Type u} [CommRing V] {A B : Over (Spec (.of V))}

/-- **The kernel of a finite morphism is affine.** Let `ψ : A ⟶ B` be a morphism of schemes over
`Spec V` whose underlying morphism is finite, with `B` a monoid object. Then there are a finite
`V`-algebra `S`, flat if `ψ` is flat, and a monomorphism `i : Spec S ⟶ A` over `Spec V` with
`i ≫ ψ = 1` through which every point `z` of `A` with `z ≫ ψ = 1` factors. -/
theorem exists_spec_kernel_of_isFinite [MonObj B] (ψ : A ⟶ B) [IsFinite ψ.left] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra V S) (_ : Module.Finite V S)
      (_ : Flat ψ.left → Module.Flat V S) (i : Over.mk (Spec.algebraMap V S) ⟶ A),
      Mono i ∧ i ≫ ψ = 1 ∧ ∀ ⦃T : Over (Spec (.of V))⦄ (z : T ⟶ A), z ≫ ψ = 1 → ∃ w, w ≫ i = z := by
  -- The kernel is the pullback of `ψ` along the unit section `s`, a monomorphism.
  let s : Spec (.of V) ⟶ B.left := (1 : 𝟙_ (Over (Spec (.of V))) ⟶ B).left
  have hs : s ≫ B.hom = 𝟙 _ := Over.w (1 : 𝟙_ (Over (Spec (.of V))) ⟶ B)
  have : Mono s := mono_of_mono_fac hs
  have h_one (T : Over (Spec (.of V))) : (1 : T ⟶ B).left = T.hom ≫ s := by
    rw [← MonObj.comp_one (toUnit T), Over.comp_left, Over.toUnit_left]
  obtain ⟨R, φ, e, he, hfin, hflat⟩ := ψ.left.exists_iso_Spec_pullback_of_isFinite s
  let := φ.hom.toAlgebra
  have hφ : Spec.algebraMap V R = Spec.map φ := rfl
  have hfst : e.inv ≫ pullback.fst ψ.left s ≫ A.hom = Spec.algebraMap V R := by
    rw [← Over.w ψ, pullback.condition_assoc, hs, Category.comp_id, ← he, Iso.inv_hom_id_assoc,
      hφ]
  let i : Over.mk (Spec.algebraMap V R) ⟶ A := Over.homMk (e.inv ≫ pullback.fst ψ.left s) hfst
  have hi_left : i.left = e.inv ≫ pullback.fst ψ.left s := rfl
  have : Mono i.left := hi_left ▸ inferInstance
  refine ⟨R, inferInstance, inferInstance, hfin, hflat, i, Over.mono_of_mono_left i, ?_,
    fun T z hz ↦ ?_⟩
  · ext : 1
    rw [Over.comp_left, h_one, hi_left, Category.assoc, pullback.condition, ← he,
      Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  · -- A point killed by `ψ` lifts to the pullback.
    have hz' : z.left ≫ ψ.left = T.hom ≫ s := by rw [← Over.comp_left, hz, h_one]
    let w : T ⟶ Over.mk (Spec.algebraMap V R) :=
      Over.homMk (pullback.lift z.left T.hom hz' ≫ e.hom) (by simp [hφ, he])
    have hw_left : w.left = pullback.lift z.left T.hom hz' ≫ e.hom := rfl
    refine ⟨w, ?_⟩
    ext : 1
    rw [Over.comp_left, hi_left, hw_left, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]

variable {K S : Type u} [Field K] [CharZero K] [IsAlgClosed K] [Algebra V K] [FaithfulSMul V K]
  [CommRing S] [Algebra V S] [Module.Finite V S] [Module.Flat V S] [GrpObj A] [GrpObj B]

/-- **A closed condition on a kernel is tested at torsion points.** Let `V ⊆ K` with `K`
algebraically closed of characteristic zero, `ψ : A ⟶ B` a homomorphism of group schemes over
`Spec V`, and `i : Spec S ⟶ A` a monomorphism with `S` finite and flat over `V` whose points are the
points of `A` killed by `ψ`. Let `r : A.left ⟶ Y` be a morphism of schemes and `j : Z ⟶ Y` a closed
immersion. If `r` maps every `K`-point of finite order of the kernel into `Z`, then it maps
every point of the kernel into `Z`. -/
theorem exists_comp_eq_comp_of_forall_isOfFinOrder_of_kernel (ψ : A ⟶ B) [IsMonHom ψ]
    (i : Over.mk (Spec.algebraMap V S) ⟶ A) [Mono i] (hi : i ≫ ψ = 1)
    (hker : ∀ ⦃T : Over (Spec (.of V))⦄ (z : T ⟶ A), z ≫ ψ = 1 → ∃ w, w ≫ i = z)
    {Y Z : Scheme.{u}} (j : Z ⟶ Y) [IsClosedImmersion j] (r : A.left ⟶ Y)
    (hr : ∀ s : Over.mk (Spec.algebraMap V K) ⟶ A, IsOfFinOrder s → s ≫ ψ = 1 →
      ∃ l : Spec (.of K) ⟶ Z, l ≫ j = s.left ≫ r)
    ⦃T : Over (Spec (.of V))⦄ (z : T ⟶ A) (hz : z ≫ ψ = 1) :
    ∃ l : T.left ⟶ Z, l ≫ j = z.left ≫ r := by
  -- The image of `i` is the kernel of `ψ`, so it is stable under `(x, y, w) ↦ x * y⁻¹ * w`.
  have h_coset ⦃T : Over (Spec (.of V))⦄ (x y w : T ⟶ Over.mk (Spec.algebraMap V S)) :
      ∃ u, u ≫ i = x ≫ i * (y ≫ i)⁻¹ * w ≫ i :=
    hker _ (by simp [MonObj.mul_comp, GrpObj.inv_comp, hi])
  -- `Spec S` has finitely many `K`-points, the `K`-points of the finite `K`-algebra `K ⊗[V] S`.
  have : Finite (S →ₐ[V] K) := Finite.of_equiv _ (AlgHom.liftEquiv V K S K).symm
  -- So the powers of a `K`-point of the kernel are among finitely many points, and it has finite
  -- order.
  have h_tors (o : S →ₐ[V] K) : IsOfFinOrder (specOverMap o ≫ i) := by
    refine finite_powers.mp ((Set.finite_range fun o' : S →ₐ[V] K ↦ specOverMap o' ≫ i).subset ?_)
    rintro _ ⟨n, rfl⟩
    have hn : ((specOverMap o ≫ i) ^ n) ≫ ψ = 1 := by
      rw [← IsMonHom.monoidHom_apply, map_pow, IsMonHom.monoidHom_apply, Category.assoc, hi,
        MonObj.comp_one, one_pow]
    obtain ⟨w, hw⟩ := hker _ hn
    obtain ⟨o', ho'⟩ := exists_algHom_SpecMap_eq w.left (Over.w w)
    refine ⟨o', ?_⟩
    dsimp only
    rw [← hw]
    congr 1
    ext : 1
    rw [specOverMap_left, ho']
  -- The ideal `I` cuts out the locus of `Spec S` that `r` maps into `Z`; it vanishes at every
  -- `K`-point.
  obtain ⟨I, -, hI⟩ := Scheme.Hom.exists_ideal_le_ker_iff_factors j (i.left ≫ r)
  have h_pts (o : S →ₐ[V] K) : I ≤ RingHom.ker (o : S →+* K) := by
    obtain ⟨l, hl⟩ := hr _ (h_tors o) (by simp [hi])
    exact (hI (o : S →+* K)).mpr ⟨l, by simpa using hl⟩
  -- By Cartier's theorem `I = 0`, so `r` maps all of `Spec S` into `Z`.
  have hI_zero : I ≤ RingHom.ker (RingHom.id S) := fun s hs ↦ by
    by_contra hs_ne
    obtain ⟨o, ho⟩ := exists_algHom_apply_ne_zero_of_coset (K := K) h_coset hs_ne
    exact ho (h_pts o hs)
  obtain ⟨l, hl⟩ := (hI _).mp hI_zero
  obtain ⟨w, rfl⟩ := hker z hz
  exact ⟨w.left ≫ l, by simpa using congrArg (w.left ≫ ·) hl⟩

omit [Module.Finite V S] [Module.Flat V S] in
/-- **Cartier density for kernels.** Let `V ⊆ K` with `K` algebraically closed of characteristic
zero and `ψ : A ⟶ B` a homomorphism of group schemes over `Spec V` whose underlying morphism is
finite and flat. Let `r : A.left ⟶ Y` be a morphism of schemes and `j : Z ⟶ Y` a closed
immersion. If `r` maps every `K`-point of finite order of the kernel of `ψ` into `Z`, then it maps
every point of the kernel, with values in any scheme over `V`, into `Z`. -/
theorem exists_comp_eq_comp_of_forall_isOfFinOrder (ψ : A ⟶ B) [IsMonHom ψ] [IsFinite ψ.left]
    [Flat ψ.left] {Y Z : Scheme.{u}} (j : Z ⟶ Y) [IsClosedImmersion j] (r : A.left ⟶ Y)
    (hr : ∀ s : Over.mk (Spec.algebraMap V K) ⟶ A, IsOfFinOrder s → s ≫ ψ = 1 →
      ∃ l : Spec (.of K) ⟶ Z, l ≫ j = s.left ≫ r)
    ⦃T : Over (Spec (.of V))⦄ (z : T ⟶ A) (hz : z ≫ ψ = 1) :
    ∃ l : T.left ⟶ Z, l ≫ j = z.left ≫ r := by
  obtain ⟨S, _, _, _, hflat, i, _, hi, hker⟩ := exists_spec_kernel_of_isFinite ψ
  have := hflat inferInstance
  exact exists_comp_eq_comp_of_forall_isOfFinOrder_of_kernel ψ i hi hker j r hr z hz

end TauCeti.AlgebraicGeometry
