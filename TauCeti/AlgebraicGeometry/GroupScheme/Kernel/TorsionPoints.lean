/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Group.Coset
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Closed conditions on the kernel of a finite flat homomorphism are tested at torsion points

Let `f : G ⟶ H` be a homomorphism of group schemes over a ring `V` whose underlying morphism is
finite and flat, and let `K ⊇ V` be an algebraically closed field of characteristic zero. The
kernel of `f` is finite and flat over `Spec V` (`TauCeti.GroupScheme.isFinite_kernel_hom`,
`TauCeti.GroupScheme.flat_kernel_hom`), so it is `Spec S` for a finite flat `V`-algebra `S`. Its
`K`-points are the `V`-algebra maps `S → K`, finitely many, so each has finite order. A closed
condition on the kernel, given by a morphism `r` from `G` and a closed immersion `j : Z ⟶ Y`, is
cut out on `Spec S` by an ideal `I`. If it holds at every `K`-point of finite order, then `I`
vanishes at every `V`-algebra map `S → K`, so `I = 0` by Cartier's theorem for cosets
(`TauCeti.AlgebraicGeometry.exists_algHom_apply_ne_zero_of_coset`), and the condition holds at
every point of the kernel, with values in any scheme over `V`.

## Main results

* `TauCeti.GroupScheme.exists_comp_eq_comp_of_forall_isOfFinOrder`: a closed condition that holds
  at the `K`-points of finite order of the kernel of a finite flat homomorphism holds at every
  point of the kernel.

## References

* Adapted from `New.Variety.ker_factors_of_points` in
  `src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0), stated there for a valuation subring of `ℂ`, commutative group schemes and a
  separated target.
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {V K : Type u} [CommRing V] [Field K] [CharZero K] [IsAlgClosed K] [Algebra V K]
  [FaithfulSMul V K]

/-- **Cartier density for kernels.** Let `V ⊆ K` with `K` algebraically closed of characteristic
zero, and `f : G ⟶ H` a homomorphism of group schemes over `Spec V` whose underlying morphism is
finite and flat. Let `r : G.X.left ⟶ Y` be a morphism of schemes and `j : Z ⟶ Y` a closed
immersion. If `r` maps every `K`-point of finite order of the kernel of `f` into `Z`, then it maps
every point of the kernel, with values in any scheme over `V`, into `Z`. -/
theorem exists_comp_eq_comp_of_forall_isOfFinOrder {G H : Grp (Over (Spec (.of V)))} (f : G ⟶ H)
    [IsFinite f.hom.hom.left] [Flat f.hom.hom.left] {Y Z : Scheme.{u}} (j : Z ⟶ Y)
    [IsClosedImmersion j] (r : G.X.left ⟶ Y)
    (hr : ∀ s : Over.mk (Spec.algebraMap V K) ⟶ G.X, IsOfFinOrder s → s ≫ f.hom.hom = 1 →
      ∃ l : Spec (.of K) ⟶ Z, l ≫ j = s.left ≫ r)
    ⦃T : Over (Spec (.of V))⦄ (z : T ⟶ G.X) (hz : z ≫ f.hom.hom = 1) :
    ∃ l : T.left ⟶ Z, l ≫ j = z.left ≫ r := by
  -- The kernel is `Spec S` for a finite flat `V`-algebra `S`.
  obtain ⟨S, φ, e, he, hfin, hflat⟩ := (kernel f).X.hom.exists_iso_Spec_of_isFinite
  let := φ.hom.toAlgebra
  have : Module.Finite V S := RingHom.finite_algebraMap.mp hfin
  have : Module.Flat V S := RingHom.flat_algebraMap_iff.mp (hflat inferInstance)
  have hS : Spec.algebraMap V S = Spec.map φ := by
    rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let eS : Over.mk (Spec.algebraMap V S) ≅ (kernel f).X :=
    Over.isoMk e.symm (by
      rw [Iso.symm_hom, Iso.inv_comp_eq]
      exact he.symm.trans (congrArg (e.hom ≫ ·) hS.symm))
  -- `i` presents the kernel; its points are the points of `G` killed by `f`.
  let i : Over.mk (Spec.algebraMap V S) ⟶ G.X := eS.hom ≫ (kernel.ι f).hom.hom
  have hker ⦃T : Over (Spec (.of V))⦄ (x : T ⟶ G.X) (hx : x ≫ f.hom.hom = 1) :
      ∃ w, w ≫ i = x :=
    ⟨kernelLift x hx ≫ eS.inv, by simp [i]⟩
  have hi : i ≫ f.hom.hom = 1 := by simp [i]
  -- So the image of `i` is stable under `(x, y, w) ↦ x * y⁻¹ * w`.
  have h_coset ⦃T : Over (Spec (.of V))⦄ (x y w : T ⟶ Over.mk (Spec.algebraMap V S)) :
      ∃ u, u ≫ i = x ≫ i * (y ≫ i)⁻¹ * w ≫ i :=
    hker _ (by simp [MonObj.mul_comp, GrpObj.inv_comp, hi])
  -- The `K`-points of the kernel are the `V`-algebra maps `S → K`, finitely many.
  have : Finite (S →ₐ[V] K) := Finite.of_equiv _ (AlgHom.liftEquiv V K S K).symm
  have : Finite (Over.mk (Spec.algebraMap V K) ⟶ (kernel f).X) := by
    refine Finite.of_surjective (fun o : S →ₐ[V] K ↦ specOverMap o ≫ eS.hom) fun y ↦ ?_
    obtain ⟨o, ho⟩ := exists_algHom_SpecMap_eq (y ≫ eS.inv).left (Over.w (y ≫ eS.inv))
    refine ⟨o, ?_⟩
    rw [← Iso.eq_comp_inv]
    ext : 1
    rw [specOverMap_left, ho]
  -- So every `K`-point of the kernel has finite order, and so has its image in `G`.
  have h_tors (o : S →ₐ[V] K) : IsOfFinOrder (specOverMap o ≫ i) := by
    have h := (IsMonHom.monoidHom (kernel.ι f).hom.hom (Over.mk (Spec.algebraMap V K))).isOfFinOrder
      (isOfFinOrder_of_finite (specOverMap o ≫ eS.hom))
    rwa [IsMonHom.monoidHom_apply, Category.assoc] at h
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

end TauCeti.GroupScheme
