/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Tensor
import TauCeti.Algebra.AlgebraicGroup.Smooth.Points
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Crossed

/-!
# The obstruction to lifting crossed cocycles is in `H²`

Let `G = Spec H` be a formally smooth affine group over a commutative ring `k` with finite cotangent
space at the identity, and let `𝔤` be its Lie algebra. Let a group `Γ` act on `G` by automorphisms.
A crossed cocycle `c : Γ → G(A)` over a `k`-algebra `A` gives a representation of `Γ` on `A ⊗ 𝔤`,
the adjoint representation of `c`.

Let `I` be an ideal of square zero in a `k`-algebra `R`, and let `ψ : A → R ⧸ I` be a homomorphism.
The obstruction to a lift of the crossed cocycle `ψ(c)` to `R` is in `H²(Γ, I ⊗[A] (A ⊗ 𝔤))`. This
file proves that `ψ(c)` has a lift if this group is zero. For homomorphisms to `G(R ⧸ I)`, that is,
for the trivial action of `Γ` on `G`, the obstruction class itself is
`Ideal.congruenceLiftObstruction`.

Now suppose that `A` corepresents the crossed cocycles, and that `c` is the universal crossed
cocycle. Let `f` be an element of `A` such that `H²(Γ, N ⊗[A] (A ⊗ 𝔤)) = 0` for each `A`-module `N`
on which `f` is surjective. Then the localization `A[1/f]` is formally smooth over `k`. So the
scheme of crossed cocycles is formally smooth where the obstruction groups are zero.

Here `Γ` is an abstract group, and `H²` is its group cohomology, without a topology. The main
example is a discrete quotient of the discretized Weil group of a local field. This file does not
compare these obstruction groups with the continuous cohomology of the Weil group.

## Main results

* `TauCeti.CrossedCocycle.exists_map_mapValue_eq_of_subsingleton_H2`: lifting of crossed cocycles.
* `CategoryTheory.Functor.CorepresentableBy.formallySmooth_away_of_subsingleton_H2`: formal
  smoothness of a localization of the ring that corepresents the crossed cocycles.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1 and
  §VIII.2.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2 and §3.
-/

public section

open CategoryTheory TensorProduct WithConv

noncomputable section

universe u

namespace TauCeti.CrossedCocycle

open TauCeti.HopfAlgebra TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  [Algebra.FormallySmooth k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] {ρ : Γ →* Aut H}

variable {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] {I : Ideal R}

/-- **`H²` obstructs lifts of crossed cocycles along square-zero extensions.** Let `I` be an ideal
of `R`, and let `A` act on `I` through `ψ : A → R ⧸ I`, so that `I` has square zero. Let `c` be a
crossed cocycle with values in the points of a formally smooth affine group over `A`. If the second
cohomology of `I ⊗[A] (A ⊗ 𝔤)`, with the adjoint representation of `c`, is zero, then the image of
`c` over `R ⧸ I` is the image of a crossed cocycle over `R`. -/
theorem exists_map_mapValue_eq_of_subsingleton_H2 [Module A I] {ψ : A →ₐ[k] R ⧸ I}
    (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)
    (c : CrossedCocycle (pointsAction ρ A))
    [Subsingleton (groupCohomology.H2
      (Rep.of ((Representation.trivial A Γ I).tprod c.adjointRepresentation)))] :
    ∃ c' : CrossedCocycle (pointsAction ρ R),
      c'.map _ (mapValue_pointsAction ρ (Ideal.Quotient.mkₐ k I)) =
        c.map _ (mapValue_pointsAction ρ ψ) := by
  have := Ideal.isScalarTower_of_forall_smul_eq hψ
  have hI : I * I ≤ ⊥ := Ideal.mul_self_le_bot_of_forall_smul_eq hψ
  have hker : congruenceSubgroup k H I =
      (AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ k I)).ker :=
    Subgroup.ext fun _ ↦ mem_congruenceSubgroup_iff_mapValue_eq_one
  refine groupCohomology.exists_crossedCocycle_map_eq_of_subsingleton_H2
    (M := Rep.of ((Representation.trivial A Γ I).tprod c.adjointRepresentation)) _
    (AlgHom.mapValue_surjective_of_formallySmooth (Ideal.Quotient.mkₐ_surjective k I)
      ⟨2, by rwa [Ideal.Quotient.mkₐ_ker, pow_two, Ideal.zero_eq_bot, ← le_bot_iff]⟩) _
    ((tensorEquivCongruenceSubgroup A hI).trans (MulEquiv.subgroupCongr hker)) fun γ x hx m ↦ ?_
  refine Subtype.ext ?_
  have hx' : AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x = AlgHom.mapValue ψ (c γ) := by
    simpa using hx
  have h := coe_tensorEquivCongruenceSubgroup_semidirectAdjoint hI hψ ρ ⟨c γ, γ⟩ hx' m
  rw [← adjointRepresentation_apply] at h
  rw [MonoidHom.coe_kerConj_apply]
  -- `MulEquiv.subgroupCongr` does not change the point, and `Γ` acts trivially on `I`.
  exact h

end TauCeti.CrossedCocycle

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  [Algebra.FormallySmooth k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] {ρ : Γ →* Aut H}
  {A : CommAlgCat.{u} k} (e : (cocycleFunctor ρ).CorepresentableBy A)

omit [Algebra.FormallySmooth k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] in
/-- If `A` corepresents the crossed cocycles and `c` is the crossed cocycle that corresponds to the
identity of `A`, then a homomorphism `g` corresponds to the image of `c` under `g`. -/
theorem homEquiv_eq_map_of_homEquiv_id_eq {c : CrossedCocycle (pointsAction ρ A)}
    (hc : e.homEquiv (𝟙 A) = c) {B : CommAlgCat.{u} k} (g : A ⟶ B) :
    e.homEquiv g = c.map (AlgHom.mapValue g.hom) (mapValue_pointsAction ρ g.hom) := by
  rw [e.homEquiv_eq g, hc]
  exact crossedCocycleFunctor_map_eq_map (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun S ↦ pointsAction ρ S) (fun _ _ f θ x ↦ mapValue_pointsAction ρ f.hom θ x) g c

include e in
/-- **The scheme of crossed cocycles is formally smooth where `H²` is zero.** Let `A` corepresent
the crossed cocycles of `Γ` with values in a formally smooth affine group, and let `c` be the
universal crossed cocycle. Let `f` be an element of `A` such that the second cohomology of
`N ⊗[A] (A ⊗ 𝔤)`, with the adjoint representation of `c`, is zero for each `A`-module `N` on which
multiplication by `f` is surjective. Then `A[1/f]` is formally smooth. -/
theorem formallySmooth_away_of_subsingleton_H2 {c : CrossedCocycle (pointsAction ρ A)}
    (hc : e.homEquiv (𝟙 A) = c) {f : A}
    (h : ∀ (N : Type u) [AddCommGroup N] [Module A N], (Function.Surjective fun n : N ↦ f • n) →
      Subsingleton (groupCohomology.H2 (Rep.of
        ((Representation.trivial A Γ N).tprod c.adjointRepresentation)))) :
    Algebra.FormallySmooth k (Localization.Away f) := by
  refine .of_comp_surjective fun B _ _ I hI p ↦ ?_
  have hI' : I * I ≤ ⊥ := by rw [← pow_two, hI]
  let ψ : A →ₐ[k] B ⧸ I := p.comp (IsScalarTower.toAlgHom k A (Localization.Away f))
  have hf : IsUnit (ψ f) := (IsLocalization.Away.algebraMap_isUnit f).map p
  -- The ideal `I` is a module over `B ⧸ I`, and so over `A`.
  let _ : Module (B ⧸ I) I := Module.IsTorsionBySet.module (I := I) fun n r ↦
    Subtype.ext (hI' (Ideal.mul_mem_mul r.property n.property))
  let _ : Module A I := Module.compHom I (ψ : A →+* B ⧸ I)
  -- This is the definition of `Module.compHom`.
  have hsmul (a : A) (n : I) : a • n = ψ a • n := rfl
  have hψ (a : A) (r : B) (n : I) (hr : Ideal.Quotient.mk I r = ψ a) :
      ((a • n : I) : B) = r * n := by
    rw [hsmul, ← hr]
    -- This is the definition of the action of `R ⧸ I` in `Module.IsTorsionBySet.module`.
    rfl
  have := h I fun n ↦ ⟨hf.unit⁻¹ • n, by
    simp only [hsmul]
    exact smul_inv_smul hf.unit n⟩
  obtain ⟨c', hc'⟩ := CrossedCocycle.exists_map_mapValue_eq_of_subsingleton_H2 hψ c
  let g : A ⟶ .of k B := e.homEquiv.symm c'
  have hg : (Ideal.Quotient.mkₐ k I).comp g.hom = ψ := by
    have h : g ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) = CommAlgCat.ofHom ψ :=
      (e.homEquiv_symm_comp (Y := .of k B) c' _).trans <| (Equiv.symm_apply_eq _).2 <|
        hc'.trans (homEquiv_eq_map_of_homEquiv_id_eq e hc (B := .of k (B ⧸ I))
          (CommAlgCat.ofHom ψ)).symm
    exact congrArg CommAlgCat.Hom.hom h
  have hgf : IsUnit (g.hom f) := by
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩]
    exact (AlgHom.congr_fun hg f).symm ▸ hf
  refine ⟨IsLocalization.liftAlgHom (M := .powers f) (f := g.hom) ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    simpa using hgf.pow n
  · refine IsLocalization.algHom_ext (.powers f) (AlgHom.ext fun a ↦ ?_)
    exact (congrArg (Ideal.Quotient.mk I) (IsLocalization.lift_eq _ a)).trans
      (AlgHom.congr_fun hg a)

end CategoryTheory.Functor.CorepresentableBy
