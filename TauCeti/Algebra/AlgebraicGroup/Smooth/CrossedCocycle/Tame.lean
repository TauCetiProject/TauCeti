/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Cocycles.TrivialOn
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Obstruction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.TwistedCoinvariants
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.RepresentationTheory.BaseChange.Coinvariants
import TauCeti.RepresentationTheory.Invariants.InvertibleOrder
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange

/-!
# Formal smoothness of the scheme of crossed cocycles of an extension of the tame group

Let `G = Spec H` be a formally smooth affine group over a commutative ring `k` with finite cotangent
space at the identity, and let `𝔤` be its Lie algebra. Let `W` be an extension of the tame group
`⟨F, τ | F * τ * F⁻¹ = τ ^ q⟩` by a group `P` whose order is invertible in `k`, and let `W` act on
`G` by automorphisms. Let `χ` be the character of `W` that is trivial on `P`, with `χ F = q` and
`χ τ = 1`.

Suppose that the `k`-algebra `A` corepresents the crossed cocycles of `W` with values in `G`. Let
`K` be a field over `k`, and let `c` be a crossed cocycle over `K`, which is a point `x` of
`Spec A`. This file proves that `Spec A` is formally smooth over `k` near `x` if the only linear
form `ψ` on `K ⊗ 𝔤` with `ψ (Ad(c w) (w • z)) = χ w * ψ z` is zero. If `χ` is written as a Tate
twist, this is the condition `H⁰(W, 𝔤*(1)) = 0`. By duality it is equivalent to `H²(W, K ⊗ 𝔤) = 0`,
for the group cohomology of the abstract group `W`.

The proof does not use that `H²` commutes with base change. The condition says that the coinvariants
of the twist of `K ⊗ 𝔤` by `χ⁻¹` are zero. Coinvariants commute with base change, so by Nakayama's
lemma an element `f` of `A` with `x f ≠ 0` annihilates the coinvariants of the twist of `A ⊗ 𝔤`, for
the universal crossed cocycle. Hence the obstruction groups for `A[1/f]` are zero.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.exists_formallySmooth_away_of_charEigenspace_eq_bot`:
  the criterion for formal smoothness near a point.
* `CategoryTheory.Functor.CorepresentableBy.exists_formallySmooth_away_of_cocyclesTrivialOn`: the
  same criterion for the crossed cocycles of a group that are trivial on a normal subgroup.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Corollary VIII.2.3.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*.
-/

public section

noncomputable section

universe u

namespace CategoryTheory.Functor.CorepresentableBy

open TensorProduct TauCeti TauCeti.CommHopfAlgCat TauCeti.GraphOfGroups Representation

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type u} [Group W]
  [Algebra.FormallySmooth k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] {ρ : W →* Aut H}
  {A : CommAlgCat.{u} k} (e : (cocycleFunctor ρ).CorepresentableBy A)

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

variable {q : ℕ} {P : Subgroup W} [P.Normal]
  (t : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* W ⧸ P) (hP : IsUnit (Nat.card P : k))
  {χ : W ⧸ P →* kˣ} (hF : (χ (t (.of true)) : k) = q) (hτ : χ (t (.of false)) = 1)

include t hP hF hτ in
/-- **A criterion for formal smoothness of the scheme of crossed cocycles near a point.** Let `W` be
an extension of the tame group by a group `P` whose order is invertible in `k`, and let `χ` be the
character with `χ F = q` and `χ τ = 1`. Let `A` corepresent the crossed cocycles of `W` with values
in a formally smooth affine group, and let `x : A → K` be the point with values in a field that
corresponds to the crossed cocycle `c`. Suppose that the `χ⁻¹`-eigenspace of the dual of the adjoint
representation of `c` is zero. This says that there is no nonzero linear form `ψ` on `K ⊗ 𝔤` with
`ψ (w • z) = χ w * ψ z`. Then `A[1/f]` is formally smooth for some `f` with `x f ≠ 0`. -/
theorem exists_formallySmooth_away_of_charEigenspace_eq_bot {K : Type u} [Field K]
    [Algebra k K] (x : A →ₐ[k] K) {c : CrossedCocycle (pointsAction ρ K)}
    (hc : e.homEquiv (CommAlgCat.ofHom x) = c)
    (hx : c.adjointRepresentation.dual.charEigenspace
      ((Units.map (algebraMap k K : k →* K)).comp (χ.comp (QuotientGroup.mk' P)))⁻¹ = ⊥) :
    ∃ f : A, x f ≠ 0 ∧ Algebra.FormallySmooth k (Localization.Away f) := by
  algebraize [(x : A →+* K)]
  have : IsScalarTower k A K := .of_algHom x
  -- The algebra structure of `K` over `A` is defined by `x`.
  have hxA : IsScalarTower.toAlgHom k A K = x := rfl
  obtain ⟨cA, hcA⟩ : ∃ cA : CrossedCocycle (pointsAction ρ A), e.homEquiv (𝟙 A) = cA := ⟨_, rfl⟩
  obtain rfl : cA.map _ (mapValue_pointsAction ρ (IsScalarTower.toAlgHom k A K)) = c := by
    rw [hxA, ← hc, e.homEquiv_eq_map_of_homEquiv_id_eq hcA, CommAlgCat.hom_ofHom]
  let χA : W ⧸ P →* Aˣ := (Units.map (algebraMap k A : k →* A)).comp χ
  obtain ⟨f, hf, h⟩ := exists_algebraMap_ne_zero_smul_mem_coinvariantsKer (K := K)
      (charTwist (χA.comp (QuotientGroup.mk' P))⁻¹ cA.adjointRepresentation) <| by
    refine (Submodule.eq_bot_iff _).2 fun ψ hψ ↦ ?_
    rw [TauCeti.Representation.mem_invariants_dual_iff] at hψ
    let E := cA.adjointRepresentationBaseChangeEquiv K
    have hψ' (w : W) (u : K ⊗[A] (A ⊗[k] 𝔤)) :
        ψ (baseChange K cA.adjointRepresentation w u) = algebraMap k K (χ w) * ψ u := by
      have hw : algebraMap k K (χ w) ≠ 0 := ((χ w).isUnit.map _).ne_zero
      rw [← hψ w u, baseChange_charTwist, charTwist_apply_apply, _root_.map_smul, smul_eq_mul]
      simp [χA, ← IsScalarTower.algebraMap_apply, hw]
    have h : ψ ∘ₗ E.symm.toLinearMap = 0 := (Submodule.eq_bot_iff _).1 hx _ <|
      (mem_charEigenspace_dual_iff _ _).2 fun w z ↦ by
        simpa using (congrArg ψ (E.symm.toIntertwiningMap.isIntertwining _ _ w z)).trans (hψ' w _)
    exact LinearMap.ext fun u ↦ by simpa using LinearMap.congr_fun h (E u)
  have hPA : IsUnit (Nat.card P : A) := by simpa using hP.map (algebraMap k A)
  have := finite_invariants_of_isUnit hPA (cA.adjointRepresentation.comp P.subtype)
  exact ⟨f, by rwa [← hxA, IsScalarTower.coe_toAlgHom'],
    e.formallySmooth_away_of_subsingleton_H2 hcA fun N _ _ hN ↦
      TameCohomology.subsingleton_H2_tprod_of_smul_mem_coinvariantsKer_charTwist_inv t hPA (χ := χA)
        (by simp [χA, hF]) (by simp [χA, hτ]) cA.adjointRepresentation h hN.surjective⟩

/-- **Formal smoothness near a point, for the crossed cocycles that are trivial on a normal
subgroup.** Let `N` be a normal subgroup of `Γ` that acts trivially on the group, such that `Γ ⧸ N`
is an extension of the tame group by a group whose order is invertible in `k`. The criterion of
`exists_formallySmooth_away_of_charEigenspace_eq_bot` holds for the ring `A` that corepresents the
crossed cocycles of `Γ` that are trivial on `N`, with the adjoint representation of `Γ` itself. -/
theorem exists_formallySmooth_away_of_cocyclesTrivialOn {Γ : Type u} [Group Γ]
    {ρ : Γ →* Aut H} {N : Subgroup Γ} [N.Normal] (hN : N ≤ ρ.ker)
    (e : (cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy A) {P : Subgroup (Γ ⧸ N)} [P.Normal]
    (t : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* (Γ ⧸ N) ⧸ P)
    (hP : IsUnit (Nat.card P : k)) {χ : (Γ ⧸ N) ⧸ P →* kˣ} (hF : (χ (t (.of true)) : k) = q)
    (hτ : χ (t (.of false)) = 1) {K : Type u} [Field K] [Algebra k K] (x : A →ₐ[k] K)
    {c : CrossedCocycle (pointsAction ρ K)} (hc : (e.homEquiv (CommAlgCat.ofHom x)).val = c)
    (hx : c.adjointRepresentation.dual.charEigenspace ((Units.map (algebraMap k K : k →* K)).comp
      (χ.comp ((QuotientGroup.mk' P).comp (QuotientGroup.mk' N))))⁻¹ = ⊥) :
    ∃ f : A, x f ≠ 0 ∧ Algebra.FormallySmooth k (Localization.Away f) := by
  have he : (e.ofIso (cocyclesTrivialOnIso N hN).symm).homEquiv (CommAlgCat.ofHom x) =
      (cocyclesTrivialOnIso N hN).inv.app _ (e.homEquiv (CommAlgCat.ofHom x)) := by
    rw [ofIso_homEquiv_apply, Iso.symm_hom]
  refine exists_formallySmooth_away_of_charEigenspace_eq_bot _ t hP hF hτ x he <|
    (Submodule.eq_bot_iff _).2 fun ψ hψ ↦ (Submodule.eq_bot_iff _).1 hx ψ <|
      (mem_charEigenspace_dual_iff _ _).2 fun γ z ↦ ?_
  refine Eq.trans ?_ ((mem_charEigenspace_dual_iff _ _).1 hψ γ z)
  refine congrArg (fun a : Module.End K (K ⊗[k] 𝔤) ↦ ψ (a z)) ?_
  refine c.adjointRepresentation_eq_of_apply_eq
    (by simp only [tangentAction_apply, QuotientGroup.lift_mk]) ?_
  rw [← hc]
  exact (cocyclesTrivialOnIso_inv_app_apply_mk hN _ γ).symm

end CategoryTheory.Functor.CorepresentableBy
