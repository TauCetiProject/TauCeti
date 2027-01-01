/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Specialization
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Weyl transformations of a torus and cocharacters of its dual

Weights in one Weyl orbit give conjugate cocharacters of the dual group.
For a fixed Weyl transformation, a single point of the dual group over the base
ring acts on all these cocharacters. Its action on the dual torus is specified
on the character lattice, so the same point works over every extension algebra.

We also compare two identifications of the original torus with a fixed torus
over an extension field. The two pullbacks of characters differ by a lattice
automorphism. If conjugation over the extension realizes this automorphism
on rational torus points, then over an algebraically closed base field one
Weyl element relates the pullbacks of every character. This makes the Weyl
orbit of a weight independent of the conjugacy used to transport it.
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

private theorem pointsMap_torusPointsMulEquiv (e : X → X)
    (v : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
    (hv : ∀ x, v (.ofAdd (M.characterEquiv x)) = .ofAdd (M.characterEquiv (e x)))
    (t t' : Multiplicative X →* Rˣ) (he : ∀ x, t' (.ofAdd x) = t (.ofAdd (e x))) :
    DiagonalizableGroup.pointsMap v.toMonoidHom (M.torusPointsMulEquiv t) =
      M.torusPointsMulEquiv t' := by
  apply DiagonalizableGroup.pointsMulEquiv.injective
  rw [DiagonalizableGroup.pointsMulEquiv_pointsMap]
  refine MonoidHom.ext fun z ↦ ?_
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective a
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hv,
    M.pointsMulEquiv_torusPointsMulEquiv, M.pointsMulEquiv_torusPointsMulEquiv,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, he]

/-- If a point `g` acts through `w`, its image under any algebra map `φ` sends each
torus point `t` to `t` precomposed with the weight map of `w`. -/
theorem conj_torusPoints_eq_of_conjugatesBy (w : P.weylGroup)
    {S : Type*} [CommSemiring S] [Algebra k S] {g : WithConv (H →ₐ[k] S)}
    (hg : T.coordinateMap.hom.ConjugatesBy g (M.weylGroupEquiv.symm w).val.toMonoidHom)
    (φ : S →ₐ[k] R) (t t' : Multiplicative X →* Rˣ)
    (he : ∀ x, t' (.ofAdd x) = t (.ofAdd (w.val.weightMap x))) :
    AlgHom.mapValue φ g * M.torusPoints t * (AlgHom.mapValue φ g)⁻¹ = M.torusPoints t' := by
  have hv (x : X) : (M.weylGroupEquiv.symm w).val (.ofAdd (M.characterEquiv x)) =
      .ofAdd (M.characterEquiv (w.val.weightMap x)) := by
    rw [M.weylGroupEquiv_symm_apply, Subgroup.smul_def,
      RootPairing.Equiv.weightMap_apply_eq_smul]
  rw [mul_inv_eq_iff_eq_mul]
  rw [M.torusPoints_eq_mapDomain, M.torusPoints_eq_mapDomain, hg.mapValue_mul_mapDomain,
    M.pointsMap_torusPointsMulEquiv _ _ hv t t' he]

/-- A representative of the flipped inverse Weyl element conjugates the cocharacter
of `x` to the cocharacter of its image under the weight map. -/
theorem cocharacter_weightMap_eq_conjCocharacter_of_conjugatesBy (N : T.RootModel B b.flip)
    (w : P.weylGroup) {g : WithConv (H →ₐ[k] k)}
    (hg : T.coordinateMap.hom.ConjugatesBy g
      (N.weylGroupEquiv.symm (P.weylGroupFlipEquiv w⁻¹)).val.toMonoidHom) (x : X) :
    N.cocharacter (w.val.weightMap x) = (N.cocharacter x).conjCocharacter g := by
  rw [N.cocharacter_def, N.cocharacter_def, hg.conjCocharacter_cocharacter]
  apply congrArg T.coordinateMap.hom.cocharacter
  refine MonoidHom.ext fun z ↦ ?_
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  obtain ⟨y, rfl⟩ := N.characterEquiv.surjective a
  have hp : P.toLinearMap (w • x) y = P.toLinearMap x (P.weylGroupFlipEquiv w⁻¹ • y) := by
    simpa only [map_inv, smul_inv_smul] using
      P.toLinearMap_smul_weylGroupFlipEquiv_smul w x (P.weylGroupFlipEquiv w⁻¹ • y)
  rw [Subgroup.smul_def w, ← RootPairing.Equiv.weightMap_apply_eq_smul] at hp
  have evalPair (x : X) (y : Y) :
      (N.cocharacterEquiv x).toAddMonoidHom.toMultiplicative (.ofAdd (N.characterEquiv y)) =
        .ofAdd (P.toLinearMap x y) := by
    simpa only [DiagonalizableGroup.pairing_def, ofAdd_toAdd, RootPairing.flip_toLinearMap,
      LinearMap.flip_apply] using
      congrArg Multiplicative.ofAdd (N.pairing_characterEquiv_cocharacterEquiv y x)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  -- Write the split torus character group as its lattice for the two evaluation formulas.
  change (N.cocharacterEquiv (w.val.weightMap x)).toAddMonoidHom.toMultiplicative
      (.ofAdd (N.characterEquiv y)) =
    (N.cocharacterEquiv x).toAddMonoidHom.toMultiplicative
      ((N.weylGroupEquiv.symm (P.weylGroupFlipEquiv w⁻¹)).val (.ofAdd (N.characterEquiv y)))
  rw [N.weylGroupEquiv_symm_apply, evalPair, hp]
  -- The Weyl formula returns the carrier of `SplitTorus.characterGroup`. It is definitionally
  -- the same lattice, so `exact` can apply the second evaluation where `rw` cannot match it.
  exact (evalPair x (P.weylGroupFlipEquiv w⁻¹ • y)).symm

/-- A Weyl element `w` gives a single point of the dual group conjugating the cocharacter
of each `x` to that of `w.val.weightMap x`. On points of the dual torus, conjugation
by `g` precomposes their characters with the image of `w⁻¹` in the dual Weyl group. -/
theorem exists_cocharacter_weightMap_eq_conjCocharacter (N : T.RootModel B b.flip)
    (w : P.weylGroup) :
    ∃ g : WithConv (H →ₐ[k] k), T.coordinateMap.hom.ConjugatesBy g
        (N.weylGroupEquiv.symm (P.weylGroupFlipEquiv w⁻¹)).val.toMonoidHom ∧
      ∀ x : X, N.cocharacter (w.val.weightMap x) = (N.cocharacter x).conjCocharacter g := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ T.surjective).mp
    (N.weylGroupEquiv.symm (P.weylGroupFlipEquiv w⁻¹)).property
  exact ⟨g, hg, N.cocharacter_weightMap_eq_conjCocharacter_of_conjugatesBy w hg⟩

section Field

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)
  {R : Type*} [CommSemiring R] [Algebra k R] [Nontrivial R]

/-- If conjugation by `g` over a nonzero extension algebra acts on the rational
torus points by precomposition with `u`, then `u` is the weight map of a Weyl element. -/
theorem exists_weylGroup_weightMap_eq_of_conj_torusPoints (u : X ≃ₗ[ℤ] X)
    (g : WithConv (H →ₐ[k] R))
    (h : ∀ t : Multiplicative X →* kˣ,
      g * AlgHom.mapValue (Algebra.ofId k R) (M.torusPoints t) * g⁻¹ =
        AlgHom.mapValue (Algebra.ofId k R)
          (M.torusPoints (t.comp (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom))) :
    ∃ w : P.weylGroup, ∀ x, w.val.weightMap x = u x := by
  let v : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := AddEquiv.toMultiplicative
    (M.characterEquiv.symm.trans (u.trans M.characterEquiv)).toAddEquiv
  have hv (x : X) : v (.ofAdd (M.characterEquiv x)) = .ofAdd (M.characterEquiv (u x)) := by
    simp only [v, AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd,
      LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  have hw : v ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
    refine BialgHom.mem_weylGroup_of_conj_mapDomain_eq _ _ _ g fun z ↦ ?_
    obtain ⟨t, rfl⟩ := M.torusPointsMulEquiv.surjective z
    rw [M.pointsMap_torusPointsMulEquiv u v hv t
      (t.comp (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom) (by
        intro x
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, LinearEquiv.coe_toAddEquiv,
          LinearEquiv.coe_addEquiv_apply])]
    simpa only [M.torusPoints_eq_mapDomain] using h t
  refine ⟨M.weylGroupEquiv ⟨v, hw⟩, fun x ↦ M.characterEquiv.injective ?_⟩
  have he := M.weylGroupEquiv_apply ⟨v, hw⟩ x
  rw [Subgroup.smul_def] at he
  rw [RootPairing.Equiv.weightMap_apply_eq_smul, he]
  -- The underlying automorphism of the Weyl element just constructed is v.
  change Multiplicative.toAdd (v (.ofAdd (M.characterEquiv x))) = M.characterEquiv (u x)
  rw [hv, toAdd_ofAdd]

end Field

end SplitMaximalTorus.RootModel

end TauCeti
