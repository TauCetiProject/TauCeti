/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.LocalField
public import TauCeti.Algebra.Category.FiniteIsocrystal.FieldEquiv
public import TauCeti.Algebra.Category.FiniteIsocrystal.Witt.Comparison
public import TauCeti.NumberTheory.LocalField.Unramified.RamifiedWittVector

/-!
# Finite isocrystals over `Breve E` and over ramified Witt vectors

Let `E` be a nonarchimedean local field with residue field `𝔽_q` and uniformizer `π`, let `Breve E`
be the completion of its maximal unramified extension and `k` the residue field of `Breve E`. Let
`S` be a strict lift of `k` along `π`, and let `τ` be the automorphism of `F = S[1/π]` which
corresponds to the arithmetic Frobenius under the isomorphism `F ≃ Breve E` of
`TauCeti.IsStrictLift.breveEquiv`. By `TauCeti.IsStrictLift.breveEquiv_frobenius`, this holds if `τ`
extends a lift of `a ↦ a ^ q` to `S`. This file identifies finite isocrystals over `(F, τ)` with
finite isocrystals over `Breve E`, with its arithmetic Frobenius: restriction of scalars along
`F ≃ Breve E` is an `E`-linear symmetric monoidal equivalence. It takes the standard block `D(s, r)`
to `D(s, r)`, and so the Dieudonné–Manin classification holds over `(F, τ)`.

There are two main cases.

* If `E` has characteristic zero, then `S = 𝒪_E ⊗ W(k)` over `W(𝔽_q)`, and `τ` extends `id ⊗ φ ^ f`,
  where `q = p ^ f` and `φ` is the Frobenius of `W(k)`
  (`TauCeti.MaxUnramifiedCompletion.tensorIsocrystalEquivalence`).
* If `p` is a uniformizer of `E`, for instance if `E = ℚ_p`, then `S = W(k)` and `τ = φ ^ f`
  (`TauCeti.MaxUnramifiedCompletion.wittIsocrystalEquivalence`). For `q = p` these are Mathlib's
  isocrystals, by `TauCeti.FiniteIsocrystal.ofWitt`. The block `D(m, 1)` over `Breve E` becomes
  Mathlib's `WittVector.StandardOneDimIsocrystal p k m`
  (`TauCeti.MaxUnramifiedCompletion.wittIsocrystalEquivalenceStandardBlockOneIso`).

## Main definitions

* `TauCeti.IsStrictLift.isocrystalEquivalence`: the equivalence from finite isocrystals over
  `Breve E` to finite isocrystals over `(F, τ)`.
* `TauCeti.IsStrictLift.isocrystalEquivalenceStandardBlockIso`: it takes `D(s, r)` to `D(s, r)`.

## Main results

* `TauCeti.IsStrictLift.existsUnique_nonempty_iso_standardBlockSum`: the Dieudonné–Manin
  classification over `(F, τ)`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §1.2.1 and §8.2.3.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Definition 4.1.1.
-/

public section

open CategoryTheory IsLocalRing TensorProduct ValuativeRel
open scoped Isocrystal

universe w u

namespace TauCeti

open FiniteIsocrystal MaxUnramifiedCompletion

namespace IsStrictLift

/-! ### The equivalence -/

section Equivalence

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : 𝒪[E]} [Fact (𝓂[E] = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors 𝒪[E])]
  {S : Type*} [CommRing S] [Algebra 𝒪[E] S] {ρ : S →ₐ[𝒪[E]] 𝓀[Breve E]} (hρ : IsStrictLift π ρ)
  {F : Type*} [Field F] [Algebra S F] [IsLocalization.Away (algebraMap 𝒪[E] S π) F]
  [Algebra 𝒪[E] F] [IsScalarTower 𝒪[E] S F]

/-- **Finite isocrystals over a strict lift.** Let `S` be a strict lift of the residue field of
`Breve E`, and let `τ` be the automorphism of `F = S[1/π]` which corresponds to the arithmetic
Frobenius under `F ≃ Breve E`. Restriction of scalars along this isomorphism is an equivalence from
finite isocrystals over `Breve E` to finite isocrystals over `(F, τ)`. The coefficient ring `E₀` of
`τ` is arbitrary; the equivalence is `E`-linear for `E₀ = E`. -/
noncomputable abbrev isocrystalEquivalence {E₀ : Type*} [CommRing E₀] [Algebra E₀ F]
    {τ : F ≃ₐ[E₀] F} (hτ : ∀ x, hρ.breveEquiv F (τ x) = frobenius E (hρ.breveEquiv F x)) :
    FiniteIsocrystal.{w} (frobenius E) ≌ FiniteIsocrystal.{w} τ :=
  restrictScalarsEquivalenceOfRingEquiv (hρ.breveEquiv F).toRingEquiv hτ

/-- If `τ` fixes `E`, the equivalence `isocrystalEquivalence` is `E`-linear. -/
instance linear_isocrystalEquivalence_functor [Algebra E F] [IsScalarTower 𝒪[E] E F]
    {τ : F ≃ₐ[E] F} (hτ : ∀ x, hρ.breveEquiv F (τ x) = frobenius E (hρ.breveEquiv F x)) :
    (hρ.isocrystalEquivalence hτ : FiniteIsocrystal.{w} _ ≌ _).functor.Linear E :=
  -- The ring isomorphism underlying `AlgEquiv.ofCommutes e _` is `e` by definition
  -- (`AlgEquiv.toRingEquiv_ofCommutes`), so this is linearity of the functor along `breveEquiv`.
  linear_restrictScalarsOfRingEquiv
    (.ofCommutes (hρ.breveEquiv F).toRingEquiv hρ.breveEquiv_algebraMap_base) hτ

/-- If `τ` fixes `E`, the inverse of the equivalence `isocrystalEquivalence` is `E`-linear. -/
instance linear_isocrystalEquivalence_inverse [Algebra E F] [IsScalarTower 𝒪[E] E F]
    {τ : F ≃ₐ[E] F} (hτ : ∀ x, hρ.breveEquiv F (τ x) = frobenius E (hρ.breveEquiv F x)) :
    (hρ.isocrystalEquivalence hτ : FiniteIsocrystal.{w} _ ≌ _).inverse.Linear E :=
  (hρ.isocrystalEquivalence hτ).inverseLinear E

end Equivalence

/-! ### Standard blocks and the classification -/

section StandardBlock

-- `F` is in the universe of `E`, as are the carriers of the standard blocks over both fields.
variable {E F : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} [Fact (𝓂[E] = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors 𝒪[E])] {S : Type*} [CommRing S] [Algebra 𝒪[E] S]
  {ρ : S →ₐ[𝒪[E]] 𝓀[Breve E]} (hρ : IsStrictLift π ρ) [Field F] [Algebra S F]
  [IsLocalization.Away (algebraMap 𝒪[E] S π) F] [Algebra 𝒪[E] F] [IsScalarTower 𝒪[E] S F]
  {E₀ : Type*} [CommRing E₀] [Algebra E₀ F] {τ : F ≃ₐ[E₀] F}
  (hτ : ∀ x, hρ.breveEquiv F (τ x) = frobenius E (hρ.breveEquiv F x))

/-- The equivalence `isocrystalEquivalence` takes the standard block `D(s, r)` over `Breve E` to the
standard block `D(s, r)` over `(F, τ)`, both for the uniformizer `π` of `E`. -/
noncomputable def isocrystalEquivalenceStandardBlockIso (hπ : algebraMap E (Breve E) π ≠ 0)
    (hπF : algebraMap 𝒪[E] F π ≠ 0) (s : ℤ) (r : ℕ) :
    (hρ.isocrystalEquivalence hτ).functor.obj (standardBlock (frobenius E) hπ s r) ≅
      standardBlock τ hπF s r :=
  (standardBlockIsoRestrictScalarsOfRingEquiv (hρ.breveEquiv F).toRingEquiv hτ hπF hπ
    (hρ.breveEquiv_algebraMap_integer π) s r).symm

/-- The isomorphism `isocrystalEquivalenceStandardBlockIso` applies `Breve E ≃ F` to each
coordinate. -/
@[simp]
theorem isocrystalEquivalenceStandardBlockIso_hom_hom_apply (hπ : algebraMap E (Breve E) π ≠ 0)
    (hπF : algebraMap 𝒪[E] F π ≠ 0) (s : ℤ) (r : ℕ)
    (x : (hρ.isocrystalEquivalence hτ).functor.obj (standardBlock (frobenius E) hπ s r))
    (i : Fin r) :
    (hρ.isocrystalEquivalenceStandardBlockIso hτ hπ hπF s r).hom.hom x i =
      (hρ.breveEquiv F).symm
        (restrictScalarsOfRingEquivSemilinearEquiv (hρ.breveEquiv F).toRingEquiv hτ _ x i) := by
  rw [isocrystalEquivalenceStandardBlockIso, Iso.symm_hom]
  -- By definition `(hρ.breveEquiv F).toRingEquiv` and its inverse are the maps `hρ.breveEquiv F` and
  -- `(hρ.breveEquiv F).symm`, and the carrier of a standard block is `Fin r → _`.
  exact standardBlockIsoRestrictScalarsOfRingEquiv_inv_hom_apply _ hτ hπF hπ
    (hρ.breveEquiv_algebraMap_integer π) s r x i

/-- The inverse of `isocrystalEquivalenceStandardBlockIso` applies `F ≃ Breve E` to each
coordinate. -/
@[simp]
theorem isocrystalEquivalenceStandardBlockIso_inv_hom_apply
    (hπ : algebraMap E (Breve E) π ≠ 0) (hπF : algebraMap 𝒪[E] F π ≠ 0) (s : ℤ) (r : ℕ)
    (x : Fin r → F) (i : Fin r) :
    restrictScalarsOfRingEquivSemilinearEquiv (hρ.breveEquiv F).toRingEquiv hτ
        (standardBlock (frobenius E) hπ s r)
        ((hρ.isocrystalEquivalenceStandardBlockIso hτ hπ hπF s r).inv.hom x) i =
      hρ.breveEquiv F (x i) := by
  rw [isocrystalEquivalenceStandardBlockIso, Iso.symm_inv]
  -- By definition `(hρ.breveEquiv F).toRingEquiv` is the map `hρ.breveEquiv F`, and the carrier of a
  -- standard block is `Fin r → _`.
  exact standardBlockIsoRestrictScalarsOfRingEquiv_hom_hom_apply _ hτ hπF hπ
    (hρ.breveEquiv_algebraMap_integer π) s r x i

include hρ hτ in
/-- **The Dieudonné–Manin classification over a strict lift.** Every finite isocrystal over
`(F, τ)`, for `F = S[1/π]`, is the direct sum of the standard blocks `D(q.num, q.den)` over the
elements `q` of exactly one finite multiset of rational numbers. -/
theorem existsUnique_nonempty_iso_standardBlockSum {hπF : algebraMap 𝒪[E] F π ≠ 0}
    (D : FiniteIsocrystal.{u} τ) :
    ∃! S : Multiset ℚ, Nonempty (D ≅ standardBlockSum τ hπF S) := by
  have hπ : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 Fact.out
  let Φ := hρ.isocrystalEquivalence hτ
  have h (T : Multiset ℚ) : Nonempty (D ≅ standardBlockSum τ hπF T) ↔
      Nonempty (Φ.inverse.obj D ≅
        standardBlockSum (frobenius E) hπ.algebraMap_breve_ne_zero T) := by
    rw [← nonempty_restrictScalarsOfRingEquiv_iso_standardBlockSum_iff
      (hρ.breveEquiv F).toRingEquiv hτ hπF hπ.algebraMap_breve_ne_zero
      (hρ.breveEquiv_algebraMap_integer π)]
    exact ⟨fun ⟨i⟩ => ⟨Φ.counitIso.app D ≪≫ i⟩, fun ⟨i⟩ => ⟨(Φ.counitIso.app D).symm ≪≫ i⟩⟩
  simpa only [h] using MaxUnramifiedCompletion.existsUnique_nonempty_iso_standardBlockSum hπ _

end StandardBlock

end IsStrictLift

namespace MaxUnramifiedCompletion

/-! ### Mixed characteristic -/

section Tensor

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [CharZero E] {π : 𝒪[E]} [Fact (𝓂[E] = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors 𝒪[E])]
  {p : ℕ} [Fact p.Prime] [CharP 𝓀[E] p] [Algebra (WittVector p 𝓀[E]) 𝒪[E]]
  [Algebra (WittVector p 𝓀[E]) (WittVector p 𝓀[Breve E])]
  (hO : ∀ x : WittVector p 𝓀[E], residue 𝒪[E] (algebraMap _ 𝒪[E] x) = x.coeff 0)
  (hW : ∀ x : WittVector p 𝓀[E], (algebraMap _ (WittVector p 𝓀[Breve E]) x).coeff 0 =
    algebraMap 𝓀[E] 𝓀[Breve E] (x.coeff 0))
  {f : ℕ} (hf : Nat.card 𝓀[E] = p ^ f)
  {F : Type*} [Field F] [Algebra (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) F]
  [IsLocalization.Away (algebraMap 𝒪[E] (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) π) F]
  [Algebra 𝒪[E] F] [IsScalarTower 𝒪[E] (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) F]
  {E₀ : Type*} [CommRing E₀] [Algebra E₀ F] {τ : F ≃ₐ[E₀] F}

/-- **Finite isocrystals over `(𝒪_E ⊗ W(k))[1/π]`.** Let `E` have characteristic zero and residue
field `𝔽_q` with `q = p ^ f`, and let `k` be the residue field of `Breve E`. Let `τ` be an
automorphism of `F = (𝒪_E ⊗ W(k))[1/π]`, with the tensor product over `W(𝔽_q)`, which extends
`id ⊗ φ ^ f`. Then finite isocrystals over `Breve E` are equivalent to finite isocrystals over
`(F, τ)`. -/
noncomputable abbrev tensorIsocrystalEquivalence
    (hτ : ∀ t : 𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E],
      τ (algebraMap _ F t) = algebraMap _ F (WittVector.tensorFrobenius 𝓀[Breve E] 𝒪[E]
        (WittVector.irreducible p).maximalIdeal_eq
        ((WittVector.natCard_residueField p _).trans hf) t)) :
    FiniteIsocrystal.{w} (frobenius E) ≌ FiniteIsocrystal.{w} τ :=
  (isStrictLift_tensorReduction (π := π) hO hW Fact.out).isocrystalEquivalence
    (breveEquiv_tensorFrobenius hO hW hf (τ := (τ : F →+* F)) hτ)

end Tensor

/-! ### The absolutely unramified case -/

section Witt

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {p : ℕ} [Fact p.Prime] [CharP 𝓀[E] p]
  [Fact (𝓂[E] = Ideal.span {(p : 𝒪[E])})] [Fact ((p : 𝒪[E]) ∈ nonZeroDivisors 𝒪[E])]
  [Algebra 𝒪[E] (WittVector p 𝓀[Breve E])] {ρ : WittVector p 𝓀[Breve E] →ₐ[𝒪[E]] 𝓀[Breve E]}
  (hρ : ∀ x, ρ x = x.coeff 0) {E₀ : Type*} [CommRing E₀] [Algebra E₀ K(p, 𝓀[Breve E])]

/-- **Finite isocrystals over the Witt vectors.** Let `p` be a uniformizer of `E`, for instance
`E = ℚ_p`, let `𝔽_q` with `q = p ^ f` be the residue field of `E`, and let `k` be the residue field
of `Breve E`. Then finite isocrystals over `Breve E` are equivalent to finite isocrystals over the
fraction field `K(p, k)` of `W(k)`, with the power `φ ^ f` of its Frobenius. -/
noncomputable abbrev wittIsocrystalEquivalence {f : ℕ} (hf : Nat.card 𝓀[E] = p ^ f)
    {τ : K(p, 𝓀[Breve E]) ≃ₐ[E₀] K(p, 𝓀[Breve E])} (hτ : ∀ x, τ x = φ(p, 𝓀[Breve E])^[f] x) :
    FiniteIsocrystal.{w} (frobenius E) ≌ FiniteIsocrystal.{w} τ :=
  (WittVector.isStrictLift_constantCoeff hρ).isocrystalEquivalence fun x =>
    (congrArg _ (hτ x)).trans (breveEquiv_iterate_frobenius hρ hf x)

/-- Let `p` be a uniformizer of `E`, and let the residue field of `E` have `p` elements. The
equivalence `wittIsocrystalEquivalence` takes the standard block `D(m, 1)` over `Breve E`, for the
uniformizer `p`, to Mathlib's standard one-dimensional isocrystal
`WittVector.StandardOneDimIsocrystal p k m`. -/
noncomputable def wittIsocrystalEquivalenceStandardBlockOneIso (hf : Nat.card 𝓀[E] = p)
    {τ : K(p, 𝓀[Breve E]) ≃ₐ[E₀] K(p, 𝓀[Breve E])}
    (hτ : (τ : K(p, 𝓀[Breve E]) →+* K(p, 𝓀[Breve E])) = φ(p, 𝓀[Breve E]))
    (hp : (p : Breve E) ≠ 0) (m : ℤ) :
    (wittIsocrystalEquivalence hρ (hf.trans (pow_one p).symm) (RingHom.congr_fun hτ)).functor.obj
        (standardBlock (frobenius E) hp m 1) ≅
      ofWitt τ hτ (_root_.WittVector.StandardOneDimIsocrystal p 𝓀[Breve E] m) :=
  -- `RingHom.congr_fun hτ x` is an equation for `φ x`, which is `φ^[1] x` by definition.
  have hpK : (p : K(p, 𝓀[Breve E])) ≠ 0 := _root_.WittVector.FractionRing.p_ne_zero p _
  (standardBlockIsoRestrictScalarsOfRingEquiv _ _ hpK hp (by simp) m 1).symm ≪≫
    standardBlockOneIsoOfWitt τ hτ hpK m

/-- The isomorphism `wittIsocrystalEquivalenceStandardBlockOneIso` applies `Breve E ≃ K(p, k)` to
the only coordinate. -/
@[simp]
theorem wittIsocrystalEquivalenceStandardBlockOneIso_hom_hom_apply (hf : Nat.card 𝓀[E] = p)
    {τ : K(p, 𝓀[Breve E]) ≃ₐ[E₀] K(p, 𝓀[Breve E])}
    (hτ : (τ : K(p, 𝓀[Breve E]) →+* K(p, 𝓀[Breve E])) = φ(p, 𝓀[Breve E]))
    (hp : (p : Breve E) ≠ 0) (m : ℤ)
    (x : (wittIsocrystalEquivalence hρ (hf.trans (pow_one p).symm)
      (RingHom.congr_fun hτ)).functor.obj (standardBlock (frobenius E) hp m 1)) :
    (wittIsocrystalEquivalenceStandardBlockOneIso hρ hf hτ hp m).hom.hom x =
      ((WittVector.isStrictLift_constantCoeff hρ).breveEquiv K(p, 𝓀[Breve E])).symm
        (restrictScalarsOfRingEquivSemilinearEquiv _ _
          (standardBlock (frobenius E) hp m 1) x 0) := by
  rw [wittIsocrystalEquivalenceStandardBlockOneIso, Iso.trans_hom, FiniteIsocrystal.hom_comp,
    LinearMap.comp_apply, standardBlockOneIsoOfWitt_hom_hom, Iso.symm_hom]
  -- `LinearEquiv.funUnique` evaluates a vector at `default : Fin 1`, which is `0` by definition.
  -- The carrier of the block is `Fin 1 → K(p, k)` only by definition, so `rw` cannot do this step.
  exact standardBlockIsoRestrictScalarsOfRingEquiv_inv_hom_apply _ _ _ _ _ _ _ x 0

/-- The inverse of `wittIsocrystalEquivalenceStandardBlockOneIso` applies `K(p, k) ≃ Breve E` to
the only coordinate. -/
@[simp]
theorem wittIsocrystalEquivalenceStandardBlockOneIso_inv_hom_apply (hf : Nat.card 𝓀[E] = p)
    {τ : K(p, 𝓀[Breve E]) ≃ₐ[E₀] K(p, 𝓀[Breve E])}
    (hτ : (τ : K(p, 𝓀[Breve E]) →+* K(p, 𝓀[Breve E])) = φ(p, 𝓀[Breve E]))
    (hp : (p : Breve E) ≠ 0) (m : ℤ) (a : K(p, 𝓀[Breve E])) (i : Fin 1) :
    restrictScalarsOfRingEquivSemilinearEquiv _ _ (standardBlock (frobenius E) hp m 1)
        ((wittIsocrystalEquivalenceStandardBlockOneIso hρ hf hτ hp m).inv.hom a) i =
      (WittVector.isStrictLift_constantCoeff hρ).breveEquiv K(p, 𝓀[Breve E]) a := by
  rw [wittIsocrystalEquivalenceStandardBlockOneIso, Iso.trans_inv, FiniteIsocrystal.hom_comp,
    standardBlockOneIsoOfWitt_inv_hom, Iso.symm_inv]
  -- By definition the composite sends `a` to the image of the vector with only coordinate `a`.
  exact standardBlockIsoRestrictScalarsOfRingEquiv_hom_hom_apply _ _ _ _ _ _ _ _ i

end Witt

end MaxUnramifiedCompletion

end TauCeti
