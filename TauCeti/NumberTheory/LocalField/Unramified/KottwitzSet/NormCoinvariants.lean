/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.NormCoinvariants
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# Kottwitz's set `B(T)` of a torus

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius of `Breve E` over `E` and `v` the normalized valuation of `Breve E`.
Let `T = Spec H` be a torus over `E`. It need not split over `Breve E`: let `M` be a finite normal
extension of `E` over which `T` splits, and `X_*` the group of cocharacters of `T` over `M`.

Kottwitz's theorem says that the group `B(T)` of `σ`-conjugacy classes in `T(Breve E)` is isomorphic
to the group of coinvariants of `Gal(M/E)` on `X_*`. The isomorphism is constructed here by means of
a finite Galois extension `L` of `Breve E` that contains `M` and to which `σ` extends, and the norm
`N : T(L) → T(Breve E)`, which is surjective.

* The class of `N(t)`, for `t ∈ T(L)`, goes to the class of the cocharacter `χ ↦ v(N(χ(t)))`.
* The class of a cocharacter `λ` comes from the class of `N(λ(u))`, for every `u` in `Lˣ` with
  `v(N(u)) = 1`. Since the residue field of `Breve E` is algebraically closed, these `u` are the
  uniformizers of `L`.

If `M` is Galois over `E`, a suitable field `L` exists
(`TauCeti.MaxUnramifiedCompletion.exists_isGalois_algEquiv_frobenius`). The isomorphism does not
depend on `L` or on the embedding of `M` into `L`, and the class of `N(λ(u))` does not depend on
`u`. It does not depend on `M` either, if the coinvariants for two splitting fields are identified
with those for a common normal extension.

For a torus that splits over `Breve E`, the isomorphism
`TauCeti.MaxUnramifiedCompletion.torusKottwitzMulEquiv` describes `B(T)` without an auxiliary field,
by the coinvariants of `σ` on the cocharacters over `Breve E`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv`: the isomorphism from `B(T)` to the
  coinvariants of `Gal(M/E)` on `X_*`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv_mk_galoisNorm`,
  `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv_symm_mk`: the values of the isomorphism
  and of its inverse.
* `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv_mk_galoisNorm_of_tower`: its value at
  the norm of a point over a larger field, to which Frobenius need not extend.
* `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv_eq_of_tower`: the isomorphism does not
  change if `L` is replaced by a larger field, compatibly with the embeddings of `M`.
* `TauCeti.MaxUnramifiedCompletion.coinvariantsScalarTowerEquiv_torusNormKottwitzMulEquiv`: the
  isomorphism does not depend on `M`, on `L` or on the embedding of `M` into `L`.
* `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv_mapDomain`: naturality in `T`.
* `TauCeti.TorusCommHopfAlgCat.nonempty_kottwitzSet_mulEquiv_coinvariants`: for every torus `T`
  over `E` and every finite Galois extension `M` of `E` that splits `T`, the group `B(T)` is
  isomorphic to the coinvariants of `Gal(M/E)` on `X_*`.
* `TauCeti.TorusCommHopfAlgCat.exists_nonempty_kottwitzSet_mulEquiv_coinvariants`: every torus
  over `E` has such a splitting field `M`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Sections 2.4–2.8.
* R. E. Kottwitz, *`B(G)` for all local and global fields*, arXiv:1401.5728, Sections 12–13.
* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §1.1.2.
-/

public section

open Function Representation ValuativeRel WithConv
open TauCeti.MultiplicativeType
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable {M L H : Type u} [Field M] [Algebra E M] [Normal E M] [FiniteDimensional E M]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  [CommRing H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H] (hsplit : SplitsOver E M H)
  [Group.FG (CharacterGroup E M H)] [IsMulTorsionFree (CharacterGroup E M H)]
  (hφ : ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))

/-- **The Kottwitz map of a torus.** Let `T = Spec H` be a torus over `E` that splits over a finite
normal extension `M` of `E`, and let `L` be a finite Galois extension of `Breve E` that contains `M`
and to which Frobenius extends. The group `B(T)` is isomorphic to the coinvariants of `Gal(M/E)` on
the group of cocharacters over `M`. For its values see `torusNormKottwitzMulEquiv_mk_galoisNorm` and
`torusNormKottwitzMulEquiv_symm_mk`. -/
noncomputable def torusNormKottwitzMulEquiv :
    KottwitzSet E H ≃* Multiplicative (cocharacterRepresentation E M H).Coinvariants :=
  twistedConjClassesNormMulEquivCoinvariants hsplit
    (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L)
    hφ.choose_spec (fun _ ↦ frobenius_eq_self_iff.1) normalizedValuation_comp_frobenius
    (Valuation.normalizedValuation_surjective _) fun _ hn ↦
      ker_normalizedValuation_comp_normUnits_subset_range_commutatorMap_iterate hφ.choose_spec hn

/-- The isomorphism sends the class of the norm of a point `t` with values in `L` to the class of
the cocharacter `χ ↦ v(N(χ(t)))`. Every element of `B(T)` is the class of such a norm, by
`galoisNorm_surjective`. -/
@[simp]
theorem torusNormKottwitzMulEquiv_mk_galoisNorm (t : WithConv (H →ₐ[E] L)) :
    torusNormKottwitzMulEquiv hsplit hφ (.mk _ (galoisNorm (Breve E) t)) =
      .ofAdd (Coinvariants.mk (cocharacterRepresentation E M H)
        (cocharacterOfPoint hsplit ((valuation (Breve E)).normalizedValuation.comp
          (Algebra.normUnits (Breve E))) t).toAdd) :=
  twistedConjClassesNormMulEquivCoinvariants_mk_galoisNorm hsplit _ _ _ _ _ _ t

/-- The value of the isomorphism at the class of the norm of a point `t` with values in a finite
Galois extension `L'` of `Breve E` that contains `L`. Frobenius need not extend to `L'`. -/
theorem torusNormKottwitzMulEquiv_mk_galoisNorm_of_tower {L' : Type*} [Field L'] [Algebra E L']
    [Algebra (Breve E) L'] [IsScalarTower E (Breve E) L'] [FiniteDimensional (Breve E) L']
    [IsGalois (Breve E) L'] [Algebra M L'] [IsScalarTower E M L'] [Algebra L L']
    [IsScalarTower (Breve E) L L'] [IsScalarTower M L L'] (t : WithConv (H →ₐ[E] L')) :
    torusNormKottwitzMulEquiv hsplit hφ (.mk _ (galoisNorm (Breve E) t)) =
      .ofAdd (Coinvariants.mk (cocharacterRepresentation E M H)
        (cocharacterOfPoint hsplit ((valuation (Breve E)).normalizedValuation.comp
          (Algebra.normUnits (Breve E))) t).toAdd) :=
  twistedConjClassesNormMulEquivCoinvariants_mk_galoisNorm_of_tower hsplit _ _ _ _ _ _ t

/-- **Kottwitz's representative.** The class in `B(T)` that corresponds to the class of a
cocharacter `λ` is the class of the norm of the point `λ(u)`, for every `u` in `Lˣ` whose norm to
`Breve E` is a uniformizer. -/
theorem torusNormKottwitzMulEquiv_symm_mk {u : Lˣ}
    (hu : (valuation (Breve E)).normalizedValuation (Algebra.normUnits (Breve E) u) = .ofAdd 1)
    (l : CocharacterGroup E M H) :
    (torusNormKottwitzMulEquiv hsplit hφ).symm
        (.ofAdd (Coinvariants.mk (cocharacterRepresentation E M H) l)) =
      .mk _ (galoisNorm (Breve E) (pointOfCocharacter hsplit u (.ofAdd l))) :=
  twistedConjClassesNormMulEquivCoinvariants_symm_mk hsplit _ _ _ _ _ _ hu l

/-- **Compatibility with enlarging the auxiliary extension.** If the finite Galois extension `L` of
`Breve E` is replaced by a larger one `L'`, such that the embedding of `M` into `L'` is the one into
`L` followed by the inclusion, the isomorphism does not change. -/
theorem torusNormKottwitzMulEquiv_eq_of_tower {L' : Type u} [Field L'] [Algebra E L']
    [Algebra (Breve E) L'] [IsScalarTower E (Breve E) L'] [FiniteDimensional (Breve E) L']
    [IsGalois (Breve E) L'] [Algebra M L'] [IsScalarTower E M L'] [Algebra L L']
    [IsScalarTower (Breve E) L L'] [IsScalarTower M L L'] (hφ' : ∃ φ : L' ≃ₐ[E] L',
      ∀ x, φ (algebraMap (Breve E) L' x) = algebraMap (Breve E) L' (frobenius E x)) :
    torusNormKottwitzMulEquiv hsplit hφ' = torusNormKottwitzMulEquiv hsplit hφ :=
  twistedConjClassesNormMulEquivCoinvariants_eq_of_tower hsplit _ _ _ _ _ _ _ _ _

/-- **The Kottwitz map does not depend on the choices.** Let `T` split over the finite normal
extensions `M` and `M'` of `E`, and let `L` and `L'` be finite Galois extensions of `Breve E` that
contain `M` and `M'` and to which Frobenius extends. If `M` and `M'` lie in a normal extension `P`
of `E`, for instance an algebraic closure, then the isomorphisms defined by `M`, `L` and by `M'`,
`L'` agree after the identification of the coinvariants over `M` and over `M'` with those over
`P`. -/
theorem coinvariantsScalarTowerEquiv_torusNormKottwitzMulEquiv {M' L' : Type u} [Field M']
    [Algebra E M'] [Normal E M'] [FiniteDimensional E M'] [Field L'] [Algebra E L']
    [Algebra (Breve E) L'] [IsScalarTower E (Breve E) L'] [FiniteDimensional (Breve E) L']
    [IsGalois (Breve E) L'] [Algebra M' L'] [IsScalarTower E M' L'] (hsplit' : SplitsOver E M' H)
    [Group.FG (CharacterGroup E M' H)] [IsMulTorsionFree (CharacterGroup E M' H)]
    (hφ' : ∃ φ : L' ≃ₐ[E] L',
      ∀ x, φ (algebraMap (Breve E) L' x) = algebraMap (Breve E) L' (frobenius E x))
    (P : Type*) [Field P] [Algebra E P] [Normal E P] [Algebra M P] [IsScalarTower E M P]
    [Algebra M' P] [IsScalarTower E M' P] (x : KottwitzSet E H) :
    coinvariantsScalarTowerEquiv P hsplit (torusNormKottwitzMulEquiv hsplit hφ x).toAdd =
      coinvariantsScalarTowerEquiv P hsplit' (torusNormKottwitzMulEquiv hsplit' hφ' x).toAdd := by
  obtain ⟨N, _, _, _, _, _, _, _, ⟨f⟩⟩ := exists_isGalois_tower (Breve E) L L'
  let _ : Algebra L' N := f.toRingHom.toAlgebra
  have : IsScalarTower (Breve E) L' N := .of_algHom f
  exact coinvariantsScalarTowerEquiv_twistedConjClassesNormMulEquivCoinvariants hsplit _ _ _ _ _ _
    hsplit' _ _ _ ((Valuation.normalizedValuation_surjective _).comp
      (norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) (Breve E)
        N).normUnits) P x

/-- **Naturality in the torus.** For a morphism `ψ : H →ₐc[E] H'` of coordinate rings, that is, a
homomorphism of tori from `Spec H'` to `Spec H`, the isomorphisms carry the induced map
`B(Spec H') → B(Spec H)` to the map on coinvariants induced by the map on cocharacters. -/
theorem torusNormKottwitzMulEquiv_mapDomain {H' : Type u} [CommRing H'] [HopfAlgebra E H']
    [Coalgebra.IsCocomm E H'] [Group.FG (CharacterGroup E M H')]
    [IsMulTorsionFree (CharacterGroup E M H')] (hsplit' : SplitsOver E M H') (ψ : H →ₐc[E] H')
    (c : KottwitzSet E H') :
    torusNormKottwitzMulEquiv hsplit hφ
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) ψ c) =
      .ofAdd (Coinvariants.map _ _ (cocharacterIntertwiningMap M ψ)
        (torusNormKottwitzMulEquiv hsplit' hφ c).toAdd) :=
  twistedConjClassesNormMulEquivCoinvariants_mapDomain hsplit _ _ _ _ _ _ hsplit' ψ c

end TauCeti.MaxUnramifiedCompletion

namespace TauCeti

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

open MaxUnramifiedCompletion in
/-- **Kottwitz's theorem for tori.** Let `T` be a torus over a nonarchimedean local field `E` that
splits over a finite Galois extension `M` of `E`. Then `B(T)` is isomorphic to the coinvariants of
`Gal(M/E)` on the cocharacters of `T` over `M`. The isomorphism of the proof is
`TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv`. -/
theorem TorusCommHopfAlgCat.nonempty_kottwitzSet_mulEquiv_coinvariants
    (T : TorusCommHopfAlgCat.{u} E) {M : Type u} [Field M] [Algebra E M] [FiniteDimensional E M]
    [IsGalois E M] (hsplit : SplitsOver E M T.obj) :
    Nonempty (KottwitzSet E T.obj ≃*
      Multiplicative (cocharacterRepresentation E M T.obj).Coinvariants) := by
  obtain ⟨L, _, _, _, _, _, _, hfin, _, hφ⟩ := exists_isGalois_algEquiv_frobenius (E := E) M
  have := hfin inferInstance
  exact ⟨torusNormKottwitzMulEquiv (L := L) hsplit hφ⟩

open MaxUnramifiedCompletion in
/-- For every torus `T` over a nonarchimedean local field `E` there is a finite Galois extension `M`
of `E` over which `T` splits and such that `B(T)` is isomorphic to the coinvariants of `Gal(M/E)` on
the cocharacters of `T` over `M`. -/
theorem TorusCommHopfAlgCat.exists_nonempty_kottwitzSet_mulEquiv_coinvariants
    (T : TorusCommHopfAlgCat.{u} E) :
    ∃ M : FiniteGaloisIntermediateField E (AlgebraicClosure E), SplitsOver E M T.obj ∧
      Nonempty (KottwitzSet E T.obj ≃*
        Multiplicative (cocharacterRepresentation E M T.obj).Coinvariants) :=
  (T.property.multiplicativeType E T.obj).exists_finiteGalois_splitsOver.imp fun _ hsplit ↦
    ⟨hsplit, T.nonempty_kottwitzSet_mulEquiv_coinvariants hsplit⟩

end TauCeti
