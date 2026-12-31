/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Kernel
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Torus.NewtonAverage
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# The Kottwitz map of a torus

Let `E` be a nonarchimedean local field with algebraic closure `Ē`, and let `T` be a torus over `E`,
which may be ramified. Kottwitz's isomorphism

`κ_T : B(T) ≃ X_*(T)_Γ`

identifies the group of `σ`-conjugacy classes in `T(Breve E)` with the coinvariants of
`Γ = Gal(Ē/E)` on the cocharacters of `T` over `Ē`. Its construction
(`TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv`) uses a finite normal extension `M` of
`E` over which `T` splits and a finite Galois extension `L` of `Breve E` that contains `M` and to
which Frobenius extends. This file shows that these choices, and that of the embedding of `M` into
`L`, do not matter, and defines `κ_T` without reference to them.

The rational Newton representative `ν : D → T` of a class `x` is determined by `κ_T(x)`: if
`κ_T(x)` is the class of a cocharacter `λ`, then `ν` is the rational cocharacter
`|Γ λ|⁻¹ ∑_{λ' ∈ Γ λ} λ'`. This is stated over a finite Galois splitting field `M`, on whose
cocharacters `Gal(M/E)` acts.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.kottwitzMulEquiv`: the isomorphism `κ_T`.

## Main results

Unless a full name is given, the names are in the namespace `TauCeti.TorusCommHopfAlgCat`.

* `toAdd_kottwitzMulEquiv_apply`: the value of `κ_T` computed with any fields `M` and `L` as above.
* `kottwitzMulEquiv_mk_galoisNorm`, `kottwitzMulEquiv_symm_mk`: the values of `κ_T` and of its
  inverse on representatives. Frobenius need not extend to `L` here.
* `BialgHom.kottwitzMulEquiv_mapDomain`: naturality in `T`.
* `isNewtonRepresentative_iff_kottwitzMulEquiv`: the Newton point of `x` is the average of `κ_T(x)`.
* `isNewtonRepresentative_kottwitzMulEquiv_symm_iff`: the Newton point of `κ_T⁻¹([λ])` is the
  average of `λ`.
* `mem_newtonKernel_of_smul_eq_inv`: if an element of the Galois group acts on the characters by
  inversion, all Newton points vanish.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Sections 2.4–2.8.
* R. E. Kottwitz, *`B(G)` for all local and global fields*, arXiv:1401.5728, Sections 12–13.
* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), (1.1.2.4).
-/

public section

open Multiplicative Representation ValuativeRel WithConv
open TauCeti.MaxUnramifiedCompletion TauCeti.MultiplicativeType
open scoped TensorProduct

namespace TauCeti.TorusCommHopfAlgCat

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- There is an isomorphism whose values can be computed with any finite normal splitting field `M`
and any finite Galois extension `L` of `Breve E` that contains `M` and to which Frobenius
extends. -/
private theorem exists_kottwitzMulEquiv (T : TorusCommHopfAlgCat.{u} E) :
    ∃ κ : KottwitzSet E T.obj ≃*
        Multiplicative (cocharacterRepresentation E (AlgebraicClosure E) T.obj).Coinvariants,
      ∀ (M L : Type u) [Field M] [Algebra E M] [Normal E M] [FiniteDimensional E M] [Field L]
        [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
        [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
        [Algebra M (AlgebraicClosure E)] [IsScalarTower E M (AlgebraicClosure E)]
        (hsplit : SplitsOver E M T.obj)
        (hφ : ∃ φ : L ≃ₐ[E] L, ∀ x, φ (algebraMap (Breve E) L x) =
          algebraMap (Breve E) L (frobenius E x)) (x : KottwitzSet E T.obj),
        (κ x).toAdd = coinvariantsScalarTowerEquiv (AlgebraicClosure E) hsplit
          (torusNormKottwitzMulEquiv hsplit hφ x).toAdd := by
  obtain ⟨M, hsplit⟩ := T.property.exists_finiteGalois_splitsOver
  obtain ⟨L, _, _, _, _, _, _, hfin, _, hφ⟩ := exists_isGalois_algEquiv_frobenius (E := E) M
  have := hfin inferInstance
  refine ⟨(torusNormKottwitzMulEquiv (L := L) hsplit hφ).trans
    (coinvariantsScalarTowerEquiv (AlgebraicClosure E) hsplit).toMultiplicative, ?_⟩
  intro M' L' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsplit' hφ' x
  exact coinvariantsScalarTowerEquiv_torusNormKottwitzMulEquiv hsplit hφ hsplit' hφ' _ x

/-- **The Kottwitz map `κ_T : B(T) ≃ X_*(T)_Γ`** of a torus `T` over a nonarchimedean local field
`E`, with values in the coinvariants of the absolute Galois group `Γ` of `E` on the cocharacters of
`T` over an algebraic closure. No choice of a splitting field enters: `toAdd_kottwitzMulEquiv_apply`
computes it with any suitable auxiliary fields. -/
noncomputable def kottwitzMulEquiv (T : TorusCommHopfAlgCat.{u} E) :
    KottwitzSet E T.obj ≃*
      Multiplicative (cocharacterRepresentation E (AlgebraicClosure E) T.obj).Coinvariants :=
  T.exists_kottwitzMulEquiv.choose

section Values

variable {T : TorusCommHopfAlgCat.{u} E} {M L : Type u} [Field M] [Algebra E M] [Normal E M]
  [Algebra M (AlgebraicClosure E)] [IsScalarTower E M (AlgebraicClosure E)]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  (hsplit : SplitsOver E M T.obj)

/-- **Independence of all choices.** Let `T` split over the finite normal extension `M` of `E`, and
let `L` be a finite Galois extension of `Breve E` that contains `M` and to which Frobenius extends.
Then `κ_T` is the isomorphism defined by `M` and `L`, for every embedding of `M` into the algebraic
closure of `E`. -/
theorem toAdd_kottwitzMulEquiv_apply [FiniteDimensional E M]
    (hφ : ∃ φ : L ≃ₐ[E] L,
      ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))
    (x : KottwitzSet E T.obj) :
    (T.kottwitzMulEquiv x).toAdd = coinvariantsScalarTowerEquiv (AlgebraicClosure E) hsplit
      (torusNormKottwitzMulEquiv hsplit hφ x).toAdd :=
  T.exists_kottwitzMulEquiv.choose_spec M L hsplit hφ x

/-- The value of `κ_T` at the class of the norm of a point `t` with values in a finite Galois
extension `L` of `Breve E` is the class of the cocharacter `χ ↦ v(N(χ(t)))`. Here `T` splits over
the normal extension `M` of `E`, which is contained in `L`. Frobenius need not extend to `L`. -/
theorem kottwitzMulEquiv_mk_galoisNorm (t : WithConv (T.obj →ₐ[E] L)) :
    T.kottwitzMulEquiv (.mk _ (galoisNorm (Breve E) t)) =
      .ofAdd (Coinvariants.mk _ (cocharacterScalarTowerEquiv (AlgebraicClosure E) hsplit
        (cocharacterOfPoint hsplit ((valuation (Breve E)).normalizedValuation.comp
          (Algebra.normUnits (Breve E))) t).toAdd)) := by
  obtain ⟨M', hsplit'⟩ := T.property.exists_finiteGalois_splitsOver
  obtain ⟨L', _, _, _, _, _, _, hfin, _, hφ⟩ := exists_isGalois_algEquiv_frobenius (E := E) M'
  have := hfin inferInstance
  -- Lift `t` to a point `s` with values in a common extension `N` of `L` and `L'`.
  obtain ⟨N, _, _, _, _, _, _, _, _⟩ :=
    IntermediateField.exists_common_isGalois_extension (Breve E) L L'
  let _ : Algebra E N := Algebra.compHom N (algebraMap E L)
  have : IsScalarTower E L N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E (Breve E) N := .to₁₂₄ E (Breve E) L N
  have : IsScalarTower E L' N := .to₁₃₄ E (Breve E) L' N
  let _ : Algebra M N := Algebra.compHom N (algebraMap M L)
  have : IsScalarTower M L N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E M N := .to₁₂₄ E M L N
  let _ : Algebra M' N := Algebra.compHom N (algebraMap M' L')
  have : IsScalarTower M' L' N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E M' N := .to₁₂₄ E M' L' N
  have : FiniteDimensional L N := .right (Breve E) L N
  have : IsGalois L N := .tower_top_of_isGalois (Breve E) L N
  have : FiniteDimensional L' N := .right (Breve E) L' N
  have : IsGalois L' N := .tower_top_of_isGalois (Breve E) L' N
  obtain ⟨s, rfl⟩ := galoisNorm_surjective (K := L) (L := N) hsplit
    (fun F ↦ have : FiniteDimensional (Breve E) F := .trans (Breve E) L F
      norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F N) t
  rw [WithConv.galoisNorm_galoisNorm, ← WithConv.galoisNorm_galoisNorm (K := Breve E) (L := L')]
  apply toAdd.injective
  rw [toAdd_kottwitzMulEquiv_apply hsplit' hφ, torusNormKottwitzMulEquiv_mk_galoisNorm,
    toAdd_ofAdd, toAdd_ofAdd, ← coinvariantsScalarTowerEquiv_mk, cocharacterOfPoint_galoisNorm,
    cocharacterOfPoint_galoisNorm, MonoidHom.comp_assoc, MonoidHom.comp_assoc,
    Algebra.normUnits_comp_normUnits, Algebra.normUnits_comp_normUnits,
    coinvariantsScalarTowerEquiv_mk_cocharacterOfPoint _ hsplit' hsplit]

/-- **Kottwitz's representative.** The class in `B(T)` that corresponds under `κ_T` to the class of
a cocharacter `λ` is the class of the norm of `λ(u)`, for every `u` in `Lˣ` whose norm to `Breve E`
is a uniformizer. -/
theorem kottwitzMulEquiv_symm_mk {u : Lˣ}
    (hu : (valuation (Breve E)).normalizedValuation (Algebra.normUnits (Breve E) u) = .ofAdd 1)
    (l : CocharacterGroup E (AlgebraicClosure E) T.obj) :
    T.kottwitzMulEquiv.symm (.ofAdd (Coinvariants.mk _ l)) =
      .mk _ (galoisNorm (Breve E) (pointOfCocharacter hsplit u
        (.ofAdd ((cocharacterScalarTowerEquiv (AlgebraicClosure E) hsplit).symm l)))) := by
  rw [MulEquiv.symm_apply_eq, kottwitzMulEquiv_mk_galoisNorm hsplit,
    cocharacterOfPoint_pointOfCocharacter hsplit
      (o := (valuation (Breve E)).normalizedValuation.comp _) hu,
    toAdd_ofAdd, AddEquiv.apply_symm_apply]

end Values

/-- **Naturality in the torus.** For a homomorphism `T' → T` of tori over `E`, given by a morphism
`ψ` of coordinate rings, the maps `κ_{T'}` and `κ_T` carry `B(T') → B(T)` to the map on coinvariants
induced by the map on cocharacters. -/
theorem _root_.BialgHom.kottwitzMulEquiv_mapDomain {T T' : TorusCommHopfAlgCat.{u} E}
    (ψ : T.obj →ₐc[E] T'.obj) (x : KottwitzSet E T'.obj) :
    T.kottwitzMulEquiv
        (AlgHom.TwistedConjClasses.mapDomain (frobenius E : Breve E →ₐ[E] Breve E) ψ x) =
      .ofAdd (Coinvariants.map _ _ (cocharacterIntertwiningMap (AlgebraicClosure E) ψ)
        (T'.kottwitzMulEquiv x).toAdd) := by
  obtain ⟨M, hsplit, hsplit'⟩ :=
    T.property.exists_finiteGalois_splitsOver_and T'.property
  obtain ⟨L, _, _, _, _, _, _, hfin, _, hφ⟩ := exists_isGalois_algEquiv_frobenius (E := E) M
  have := hfin inferInstance
  apply toAdd.injective
  rw [toAdd_kottwitzMulEquiv_apply (L := L) hsplit hφ, torusNormKottwitzMulEquiv_mapDomain hsplit hφ
    hsplit', toAdd_ofAdd, toAdd_ofAdd, toAdd_kottwitzMulEquiv_apply hsplit' hφ,
    coinvariantsScalarTowerEquiv_map]

section Newton

variable {T : TorusCommHopfAlgCat.{u} E} {M : Type u} [Field M] [Algebra E M] [IsGalois E M]
  [FiniteDimensional E M] (hsplit : SplitsOver E M T.obj)

/-- **The Newton point is the Galois average of `κ_T`.** Let `T` split over the finite Galois
extension `M` of `E`. A homomorphism `ν : D → T` over `E` is the rational Newton representative of a
class `x` in `B(T)` exactly when its slope on each character `χ` over `M` is the pairing of `χ` with
the average over `Gal(M/E)` of `κ_T(x)`, regarded as a class of cocharacters over `M`. -/
theorem isNewtonRepresentative_iff_kottwitzMulEquiv [Algebra M (AlgebraicClosure E)]
    [IsScalarTower E M (AlgebraicClosure E)] {x : KottwitzSet E T.obj}
    {ν : T.obj →ₐc[E] SlopeProtorus.CoordinateRing E} :
    x.IsNewtonRepresentative ν ↔ ∀ χ : CharacterGroup E M T.obj,
      (ν.splitCharacterMap M χ).toAdd = dualTensorHom ℤ _ ℚ
        ((cocharacterRepresentation E M T.obj).rationalAverage
          ((coinvariantsScalarTowerEquiv (AlgebraicClosure E) hsplit).symm
            (T.kottwitzMulEquiv x).toAdd)) (.ofMul χ) := by
  obtain ⟨L, _, _, _, _, _, _, hfin, _, hφ⟩ := exists_isGalois_algEquiv_frobenius (E := E) M
  have := hfin inferInstance
  rw [KottwitzSet.isNewtonRepresentative_iff_splitCharacterMap hsplit hφ,
    toAdd_kottwitzMulEquiv_apply hsplit hφ, AddEquiv.symm_apply_apply]

/-- **The Newton point of `κ_T⁻¹([λ])` is the rational Galois average of `λ`**: if `T` splits over
the finite Galois extension `M` of `E`, its slope on a character `χ` over `M` is the average of the
integers `⟨λ, γ χ⟩` for `γ` in `Gal(M/E)`. -/
theorem isNewtonRepresentative_kottwitzMulEquiv_symm_iff [Algebra M (AlgebraicClosure E)]
    [IsScalarTower E M (AlgebraicClosure E)] (l : CocharacterGroup E M T.obj)
    {ν : T.obj →ₐc[E] SlopeProtorus.CoordinateRing E} :
    (T.kottwitzMulEquiv.symm (.ofAdd (Coinvariants.mk _
        (cocharacterScalarTowerEquiv (AlgebraicClosure E) hsplit l)))).IsNewtonRepresentative ν ↔
      ∀ χ : CharacterGroup E M T.obj,
        (ν.splitCharacterMap M χ).toAdd =
          (∑ γ : M ≃ₐ[E] M, l (.ofMul (γ • χ)) : ℤ) / Nat.card (M ≃ₐ[E] M) := by
  simp only [isNewtonRepresentative_iff_kottwitzMulEquiv hsplit, MulEquiv.apply_symm_apply,
    toAdd_ofAdd, coinvariantsScalarTowerEquiv_symm_mk, AddEquiv.symm_apply_apply,
    dualTensorHom_rationalAverage_mk]

end Newton

/-- If some automorphism `γ` of the algebraic closure of `E` over `E` acts on the characters of `T`
by inversion, then every class in `B(T)` has trivial Newton morphism. For the norm-one torus of a
separable quadratic extension of `E`, every `γ` that is not trivial on the extension has this
property. -/
theorem mem_newtonKernel_of_smul_eq_inv {T : TorusCommHopfAlgCat.{u} E}
    {γ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hγ : ∀ χ : CharacterGroup E (AlgebraicClosure E) T.obj, γ • χ = χ⁻¹)
    (x : KottwitzSet E T.obj) :
    x ∈ KottwitzSet.newtonKernel E T.obj := by
  have hρ (l : CocharacterGroup E (AlgebraicClosure E) T.obj) :
      cocharacterRepresentation E (AlgebraicClosure E) T.obj γ l = -l := by
    rw [← cocharacterAut_apply, cocharacterAut_eq_neg_of_smul_eq_inv hγ, AddEquiv.neg_apply]
  -- The coinvariants, and hence `B(T)`, are killed by `2`.
  have hx : T.kottwitzMulEquiv x = (T.kottwitzMulEquiv x)⁻¹ := by
    obtain ⟨l, hl⟩ := Coinvariants.mk_surjective _ (T.kottwitzMulEquiv x).toAdd
    rw [← ofAdd_toAdd (T.kottwitzMulEquiv x), ← hl, ← ofAdd_neg, ← map_neg, ← hρ,
      Coinvariants.mk_self_apply]
  rw [← map_inv, T.kottwitzMulEquiv.injective.eq_iff, eq_inv_iff_mul_eq_one, ← sq] at hx
  exact (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hx⟩).mem_newtonKernel

end TauCeti.TorusCommHopfAlgCat
