/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.TorusEmbedding
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints.Conjugacy
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Weyl transformations of the cocharacters of a dual torus

The Weyl group of a root datum acts on the cocharacters of the dual datum.
An element of the normalizer realizes the action on every cocharacter at
once. Evaluation at the universal Laurent unit identifies the algebraic
maps over the base ring, including in the presence of zero divisors.

Conversely, over an algebraically closed field, a conjugation respecting
the torus over any nonzero extension algebra acts on its character lattice
through the Weyl group. Specializing the conjugator first permits using the
normalizer over the original field.
-/

public section

namespace TauCeti

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)
  {R : Type*} [CommSemiring R] [Algebra k R]

namespace SplitMaximalTorus.RootModel

private theorem torusPointsMulEquiv_comp_domCongr (e : X → X)
    (v : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
    (hv : ∀ x, v (.ofAdd (M.characterEquiv x)) = .ofAdd (M.characterEquiv (e x)))
    (t t' : Multiplicative X →* Rˣ) (he : ∀ x, t' (.ofAdd x) = t (.ofAdd (e x))) :
    (M.torusPointsMulEquiv t).ofConv.comp (MonoidAlgebra.domCongr k k v).toAlgHom =
      (M.torusPointsMulEquiv t').ofConv := by
  apply MonoidAlgebra.algHom_ext
  · intro y
    obtain ⟨x, hx⟩ := M.characterEquiv.surjective y.toAdd
    have hy : y = .ofAdd (M.characterEquiv x) := congrArg Multiplicative.ofAdd hx.symm
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MonoidAlgebra.domCongr_single, hy]
    rw [hv x]
    have ef := M.pointsMulEquiv_torusPointsMulEquiv t (M.characterEquiv (e x))
    have ef' := M.pointsMulEquiv_torusPointsMulEquiv t' (M.characterEquiv x)
    rw [LinearEquiv.symm_apply_apply] at ef ef'
    exact congrArg Units.val (ef.trans ((he x).symm.trans ef'.symm))
  · ext

/-- One point of the normalizer realizes the Weyl action on every torus point
over a given extension algebra. -/
theorem exists_conj_torus (w : P.weylGroup) :
    ∃ g : WithConv (H →ₐ[k] k), ∀ t t' : Multiplicative X →* Rˣ,
      (∀ x, t' (.ofAdd x) = t (.ofAdd (w.val.weightMap x))) →
        AlgHom.mapValue (Algebra.ofId k R) g * M.torusPoints t *
          (AlgHom.mapValue (Algebra.ofId k R) g)⁻¹ = M.torusPoints t' := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ T.surjective).mp
    (M.weylGroupEquiv.symm w).property
  let v := (M.weylGroupEquiv.symm w).val
  refine ⟨g⁻¹, fun t t' he ↦ ?_⟩
  have ht := M.torusPointsMulEquiv_comp_domCongr w.val.weightMap v (M.weylGroupEquiv_symm_apply w)
    t t' he
  rw [← HopfAlgebra.comp_pointConjugationAlgHom]
  have e (z : Multiplicative X →* Rˣ) :
      (M.torusPoints z).ofConv =
        (M.torusPointsMulEquiv z).ofConv.comp T.coordinateMap.hom.toAlgHom :=
    AlgHom.ext (M.torusPoints_apply z)
  apply WithConv.ofConv_injective
  rw [WithConv.ofConv_toConv, e, e, AlgHom.comp_assoc, hg, ← AlgHom.comp_assoc, ht]

/-- Each Weyl element acts by conjugation on the algebraic cocharacters
of the dual torus, with the same conjugating element for every weight. -/
theorem exists_conj_cocharacter (N : T.RootModel B b.flip) (w : P.weylGroup) :
    ∃ g : WithConv (H →ₐ[k] k), ∀ x : X,
      N.cocharacter (w.val.weightMap x) = (N.cocharacter x).conjCocharacter g := by
  obtain ⟨g, hg⟩ := N.exists_conj_torus (R := LaurentPolynomial k) (P.weylGroupFlipEquiv w⁻¹)
  refine ⟨g, fun x ↦ ?_⟩
  apply Cocharacter.genericPoint_injective
  rw [BialgHom.genericPoint_conjCocharacter, Cocharacter.genericPoint_eq_pointsHom,
    Cocharacter.genericPoint_eq_pointsHom, N.pointsHom_cocharacter, N.pointsHom_cocharacter,
    N.cocharacterPoints_apply, N.cocharacterPoints_apply]
  refine Eq.symm (hg _ _ fun y ↦ ?_)
  rw [RootPairing.cocharacterHom_apply, RootPairing.cocharacterHom_apply,
    RootPairing.coe_weylGroupFlipEquiv_apply, RootPairing.Equiv.autFlip_apply, Subgroup.coe_inv,
    inv_inv, RootPairing.Equiv.toHom_flip, RootPairing.Hom.flip_weightMap]
  exact congrArg (fun n : ℤ ↦ LaurentPolynomial.genericUnit k ^ n)
    (DFunLike.congr_fun (w.val.toHom.weight_coweight_transpose_apply P P y) x)

section Field

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)
  {R : Type*} [CommSemiring R] [Algebra k R] [Nontrivial R]

/-- An automorphism of the character lattice induced by conjugating all torus points
over an extension is a Weyl transformation of the original root datum. -/
theorem exists_weyl_of_conj_torus (u : X ≃ₗ[ℤ] X) (g : WithConv (H →ₐ[k] R))
    (h : ∀ t : Multiplicative X →* Rˣ, g * M.torusPoints t * g⁻¹ =
      M.torusPoints (t.comp (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom)) :
    ∃ w : P.weylGroup, ∀ x, w.val.weightMap x = u x := by
  let a := (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom
  obtain ⟨q, _, hq⟩ := g.exists_specialization_conj (K := k)
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at hq
  have hqt (t : Multiplicative X →* kˣ) : q * M.torusPoints t * q⁻¹ = M.torusPoints (t.comp a) := by
    apply hq
    rw [M.mapValue_torusPoints, M.mapValue_torusPoints, h]
    rfl
  let v : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := AddEquiv.toMultiplicative
    (M.characterEquiv.symm.trans (u.trans M.characterEquiv)).toAddEquiv
  have hv (x : X) : v (.ofAdd (M.characterEquiv x)) = .ofAdd (M.characterEquiv (u x)) := by
    -- In the original character coordinates, v is u transported by M.characterEquiv.
    change Multiplicative.ofAdd (M.characterEquiv
      (u (M.characterEquiv.symm (M.characterEquiv x)))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hw : v ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
    refine (BialgHom.mem_weylGroup_iff _ _).mpr ⟨q⁻¹, ?_⟩
    rw [inv_inv]
    refine AlgHom.ext fun z ↦ eq_of_forall_algHom_apply_eq (K := k) (k := k) fun f ↦ ?_
    obtain ⟨t, ht⟩ := M.torusPointsMulEquiv.surjective (WithConv.toConv f)
    have he := (HopfAlgebra.comp_pointConjugationAlgHom_self q (M.torusPoints t)).trans (hqt t)
    have hc := M.torusPointsMulEquiv_comp_domCongr u v hv t (t.comp a) (fun _ ↦ rfl)
    have hf : (M.torusPointsMulEquiv t).ofConv = f := congrArg WithConv.ofConv ht
    rw [← hf]
    have H₁ := DFunLike.congr_fun (WithConv.toConv_injective he) z
    have H₂ := DFunLike.congr_fun hc (T.coordinateMap.hom z)
    rw [AlgHom.comp_apply, M.torusPoints_apply] at H₁
    exact H₁.trans ((M.torusPoints_apply (t.comp a) z).trans H₂.symm)
  refine ⟨M.weylGroupEquiv ⟨v, hw⟩, fun x ↦ M.characterEquiv.injective ?_⟩
  -- The action of the Weyl group here is its action on the weight lattice.
  change M.characterEquiv (M.weylGroupEquiv ⟨v, hw⟩ • x) = M.characterEquiv (u x)
  rw [M.weylGroupEquiv_apply]
  exact congrArg Multiplicative.toAdd (hv x)

end Field

end SplitMaximalTorus.RootModel

end TauCeti
