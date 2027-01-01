/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Tensor
import TauCeti.Algebra.AlgebraicGroup.Smooth.Points
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Crossed
import TauCeti.RingTheory.Etale.Lifting
import TauCeti.RingTheory.Ideal.Quotient.SquareZero

/-!
# The obstruction to lifting crossed cocycles is in `H²`

Let `G = Spec H` be a formally smooth affine group over a commutative ring `k` with finite cotangent
space at the identity, and let `𝔤` be its Lie algebra. Let a group `Γ` act on `G` by automorphisms.
A crossed cocycle `c : Γ → G(A)` over a `k`-algebra `A` gives a representation of `Γ` on `A ⊗ 𝔤`,
the adjoint representation of `c`.

Let `I` be an ideal of square zero in a `k`-algebra `R`, and let `ψ : A → R ⧸ I` be a homomorphism.
The obstruction to a lift of the crossed cocycle `ψ(c)` to `R` is in `H²(Γ, I ⊗[A] (A ⊗ 𝔤))`. This
file proves that `ψ(c)` has a lift if this group is zero. For this statement `G` need not be
formally smooth: it is enough that the cotangent space is finite projective and that each value of
`ψ(c)` has a lift to `G(R)`. For homomorphisms to `G(R ⧸ I)`, that is,
for the trivial action of `Γ` on `G`, the obstruction class itself is
`Ideal.congruenceLiftObstruction`.

Now suppose that `A` corepresents the crossed cocycles, and that `c` is the universal crossed
cocycle. Let `f` be an element of `A` such that `H²(Γ, N ⊗[A] (A ⊗ 𝔤)) = 0` for each `A`-module `N`
on which `f` is bijective. Then the localization `A[1/f]` is formally smooth over `k`. So the
scheme of crossed cocycles is formally smooth where the obstruction groups are zero.

Here `Γ` is an abstract group, and `H²` is its group cohomology, without a topology. The main
example is a discrete quotient of the discretized Weil group of a local field. This file does not
compare these obstruction groups with the continuous cohomology of the Weil group.

## Main results

* `TauCeti.CrossedCocycle.exists_map_mapValue_eq_of_forall_exists_of_subsingleton_H2`: lifting of
  crossed cocycles whose values have lifts.
* `TauCeti.CrossedCocycle.exists_map_mapValue_eq_of_subsingleton_H2`: lifting of crossed cocycles
  with values in a formally smooth group.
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
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {ρ : Γ →* Aut H}

variable {A R : Type u} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] {I : Ideal R}

/-- **`H²` obstructs lifts of crossed cocycles along square-zero extensions.** Let `I` be an ideal
of `R`, and let `A` act on `I` through `ψ : A → R ⧸ I`, so that `I` has square zero. Let `c` be a
crossed cocycle with values in the points over `A` of an affine group whose cotangent space at the
identity is finite projective, such that the image over `R ⧸ I` of each value of `c` lifts to `R`.
If the second cohomology of `I ⊗[A] (A ⊗ 𝔤)`, with the adjoint representation of `c`, is zero, then
the image of `c` over `R ⧸ I` is the image of a crossed cocycle over `R`. -/
theorem exists_map_mapValue_eq_of_forall_exists_of_subsingleton_H2
    [Module.Projective k (Bialgebra.CotangentSpace k H)] [Module A I] {ψ : A →ₐ[k] R ⧸ I}
    (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)
    (c : CrossedCocycle (pointsAction ρ A))
    (hc : ∀ γ, ∃ g, AlgHom.mapValue (Ideal.Quotient.mkₐ k I) g = AlgHom.mapValue ψ (c γ))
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
  choose g hg using hc
  refine groupCohomology.exists_crossedCocycle_map_eq_of_subsingleton_H2
    (M := Rep.of ((Representation.trivial A Γ I).tprod c.adjointRepresentation)) _ _
    (s := g) (by simpa using hg)
    ((tensorEquivCongruenceSubgroup A hI).trans (MulEquiv.subgroupCongr hker)) fun γ m ↦ ?_
  refine Subtype.ext ?_
  have h := coe_tensorEquivCongruenceSubgroup_semidirectAdjoint hI hψ ρ ⟨c γ, γ⟩ (hg γ) m
  rw [← c.adjointRepresentation_eq_semidirectAdjoint rfl] at h
  rw [MonoidHom.coe_kerConj_apply]
  -- `MulEquiv.subgroupCongr` does not change the point, and `Γ` acts trivially on `I`.
  exact h

/-- **`H²` obstructs lifts of crossed cocycles with values in a formally smooth group.** For a
formally smooth affine group, each point over `R ⧸ I` lifts to `R`, so in
`exists_map_mapValue_eq_of_forall_exists_of_subsingleton_H2` the vanishing of the second cohomology
is enough. -/
theorem exists_map_mapValue_eq_of_subsingleton_H2 [Algebra.FormallySmooth k H] [Module A I]
    {ψ : A →ₐ[k] R ⧸ I}
    (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)
    (c : CrossedCocycle (pointsAction ρ A))
    [Subsingleton (groupCohomology.H2
      (Rep.of ((Representation.trivial A Γ I).tprod c.adjointRepresentation)))] :
    ∃ c' : CrossedCocycle (pointsAction ρ R),
      c'.map _ (mapValue_pointsAction ρ (Ideal.Quotient.mkₐ k I)) =
        c.map _ (mapValue_pointsAction ρ ψ) :=
  have hI : I * I ≤ ⊥ := Ideal.mul_self_le_bot_of_forall_smul_eq hψ
  exists_map_mapValue_eq_of_forall_exists_of_subsingleton_H2 hψ c fun _ ↦
    AlgHom.mapValue_surjective_of_formallySmooth (Ideal.Quotient.mkₐ_surjective k I)
      ⟨2, by rwa [Ideal.Quotient.mkₐ_ker, pow_two, Ideal.zero_eq_bot, ← le_bot_iff]⟩ _

end TauCeti.CrossedCocycle

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  [Algebra.FormallySmooth k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] {ρ : Γ →* Aut H}
  {A : CommAlgCat.{u} k} (e : (cocycleFunctor ρ).CorepresentableBy A)

include e in
/-- **The scheme of crossed cocycles is formally smooth where `H²` is zero.** Let `A` corepresent
the crossed cocycles of `Γ` with values in a formally smooth affine group, and let `c` be the
universal crossed cocycle. Let `f` be an element of `A` such that the second cohomology of
`N ⊗[A] (A ⊗ 𝔤)`, with the adjoint representation of `c`, is zero for each `A`-module `N` on which
multiplication by `f` is bijective. Then `A[1/f]` is formally smooth. -/
theorem formallySmooth_away_of_subsingleton_H2 {c : CrossedCocycle (pointsAction ρ A)}
    (hc : e.homEquiv (𝟙 A) = c) {f : A}
    (h : ∀ (N : Type u) [AddCommGroup N] [Module A N], (Function.Bijective fun n : N ↦ f • n) →
      Subsingleton (groupCohomology.H2 (Rep.of
        ((Representation.trivial A Γ N).tprod c.adjointRepresentation)))) :
    Algebra.FormallySmooth k (Localization.Away f) := by
  refine .of_comp_surjective fun B _ _ I hI p ↦ ?_
  have hI' : I * I ≤ ⊥ := by rw [← pow_two, hI]
  let ψ : A →ₐ[k] B ⧸ I := p.comp (IsScalarTower.toAlgHom k A (Localization.Away f))
  have hf : IsUnit (ψ f) := (IsLocalization.Away.algebraMap_isUnit f).map p
  let _ : Module A I := Ideal.moduleOfMulSelfLeBot (ψ : A →+* B ⧸ I) hI'
  have hψ (a : A) (r : B) (n : I) (hr : Ideal.Quotient.mk I r = ψ a) :
      ((a • n : I) : B) = r * n := Ideal.coe_moduleOfMulSelfLeBot_smul (ψ : A →+* B ⧸ I) hI' hr n
  -- An element `a` acts as `ψ a`, so `f` acts by a unit.
  let _ : Module (B ⧸ I) I := Ideal.moduleOfMulSelfLeBot (.id _) hI'
  have hsmul (a : A) (n : I) : a • n = ψ a • n := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ a)
    exact Subtype.ext ((hψ a r n hr).trans (Ideal.coe_moduleOfMulSelfLeBot_smul _ hI' hr n).symm)
  have := h I (by simpa only [hsmul] using hf.smul_bijective)
  obtain ⟨c', hc'⟩ := CrossedCocycle.exists_map_mapValue_eq_of_subsingleton_H2 hψ c
  let g : A ⟶ .of k B := e.homEquiv.symm c'
  have hg : (Ideal.Quotient.mkₐ k I).comp g.hom = ψ := by
    have h : g ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) = CommAlgCat.ofHom ψ :=
      (e.homEquiv_symm_comp (Y := .of k B) c' _).trans <| (Equiv.symm_apply_eq _).2 <|
        (cocycleFunctor_map_eq_map ρ (A := .of k B)
          (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)) c').trans <|
          hc'.trans (homEquiv_eq_map_of_homEquiv_id_eq e hc (B := .of k (B ⧸ I))
            (CommAlgCat.ofHom ψ)).symm
    exact congrArg CommAlgCat.Hom.hom h
  -- Localization is formally étale, so `g` extends to a lift of `p`.
  have hloc : (IsScalarTower.toAlgHom k A (Localization.Away f)).toRingHom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.2 (.of_isLocalization (.powers f))
  obtain ⟨l, hl, -⟩ :=
    (AlgHom.formallyEtale_iff_existsUnique_lift_quotient _).1 hloc B I hI g.hom p hg.symm
  exact ⟨l, hl.2⟩

end CategoryTheory.Functor.CorepresentableBy
