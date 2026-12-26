/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Normalization
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.DrinfeldSokolov
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Drinfeld–Sokolov coordinates of opers on the trivial torsor

Let `G = Spec H` be an affine group scheme of finite type over a field `k` of characteristic zero,
with a homomorphism `T → G` from the split torus of a root datum `P` with a base `b`, and let
`D + A` be a connection on the trivial `G`-torsor over a differential algebra `B`, as in
`TauCeti.Algebra.AlgebraicGroup.Oper.Basic`. Write `f = ∑ᵢ fᵢ` for the sum of the chosen negative
simple root vectors and `T(B) N(B)` for the group `BialgHom.operGaugeGroup` of gauge transformations
of opers.

Suppose that the roots span the character lattice of `T` and that `f` belongs to an `sl₂` triple
`(2ρ^∨, e₀, f)` in the Lie algebra `𝔤` of `G`. For the inclusion of a split maximal torus in a split
semisimple group these conditions say that `G` is adjoint and that the triple is a principal one.
Let `p` be a basis of `ker (ad e₀)`, indexed by `κ`. Then every oper `A` is carried by exactly one
element of `T(B) N(B)` to a connection of the form

```text
D + f + ∑ⱼ qⱼ pⱼ,   qⱼ ∈ B,
```

and the coefficients `qⱼ` are determined by `A`. They are the **Drinfeld–Sokolov coordinates** of
the oper (`IsSl2Triple.operCoords`). Two opers are related by `T(B) N(B)` exactly when their
coordinates agree, every tuple in `κ → B` occurs, and no nontrivial element of `T(B) N(B)` fixes an
oper.

The proof first makes the symbol of the oper equal to `1` by a point of the torus and then applies
the Drinfeld–Sokolov normal form for the unipotent group `N(B)`. Nothing is assumed about `B`, which
may have nilpotent elements.

## Main definitions

* `Derivation.operOfCoords`: the connection `f + ∑ⱼ qⱼ pⱼ` with coordinates `q`.
* `IsSl2Triple.operCoords`: the Drinfeld–Sokolov coordinates of an oper.

## Main results

* `Derivation.hasOperSymbol_one_iff_sub_mem_layer_zero`: a connection has symbol `1` exactly when it
  differs from `f` by an element of nonnegative weight for `ad 2ρ^∨`.
* `IsSl2Triple.existsUnique_mem_operGaugeGroup_pointGauge_eq_operOfCoords`: the normal form of an
  oper.
* `IsSl2Triple.eq_one_of_mem_operGaugeGroup_of_pointGauge_eq_self`: an oper has no nontrivial
  automorphisms.
* `IsSl2Triple.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq`: the classification of
  opers by their coordinates.
* `IsSl2Triple.operCoords_mapValue`: the coordinates are natural in the differential algebra.
* `IsSl2Triple.exists_pointGauge_eq_mapValue_iff`: the opers over `C` which come from a differential
  algebra `B` mapping to `C` are those with coordinates in the image of `B`.
* `IsSl2Triple.exists_pointGauge_mapValue_eq_mapValue_iff`: for `B` contained in `C`, opers over `B`
  which are gauge equivalent over `C` are gauge equivalent over `B`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.4, Lemma 4.2.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §1.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. 30 (1985), 1975–2036.
-/

public section

open LieAlgebra RootPairing TauCeti TensorProduct WithConv

universe u v w x

namespace Derivation

attribute [local instance] adjointComodule

section Slice

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra R B]
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))
  {κ : Type*} [Fintype κ] (p : κ → Module.Dual R (Bialgebra.CotangentSpace R H))

/-- **The connection with Drinfeld–Sokolov coordinates `q`**, relative to a family `p` of tangent
vectors: the matrix `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ` of a connection on the trivial torsor over `B`. In the
applications `p` is a basis of the centralizer of `e₀` in a principal `sl₂` triple. -/
noncomputable def operOfCoords (q : κ → B) : Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  negSimpleTangent e 1 + tangentScalarExtensionEquiv (∑ j, q j ⊗ₜ[R] p j)

/-- The connection with coordinates `q` is `∑ᵢ fᵢ + ∑ⱼ qⱼ pⱼ`. -/
theorem operOfCoords_def (q : κ → B) :
    operOfCoords e p q = negSimpleTangent e 1 + tangentScalarExtensionEquiv (∑ j, q j ⊗ₜ[R] p j) :=
  (rfl)

/-- The connection with coordinates `q`, as an element of `B ⊗ 𝔤`. -/
theorem tangentScalarExtensionEquiv_symm_operOfCoords (q : κ → B) :
    tangentScalarExtensionEquiv.symm (operOfCoords e p q) =
      1 ⊗ₜ (∑ i, (e i 1 : Module.Dual R (Bialgebra.CotangentSpace R H))) +
        ∑ j, q j ⊗ₜ[R] p j := by
  rw [operOfCoords_def, negSimpleTangent_apply, map_add, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, tmul_sum]
  simp only [Pi.one_apply]

/-- An algebra map applied to the connection with coordinates `q` acts on the coordinates. -/
@[simp]
theorem mapValue_operOfCoords {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (q : κ → B) :
    Derivation.mapValue φ (operOfCoords e p q) = operOfCoords e p (φ ∘ q) := by
  rw [operOfCoords_def, operOfCoords_def, map_add, mapValue_negSimpleTangent,
    mapValue_tangentScalarExtensionEquiv, map_sum]
  simp [Function.comp_def, Pi.one_def]

end Slice

section NormalForm

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra k B]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

section Fin

variable [Module.Finite k (Bialgebra.CotangentSpace k H)] [Finite ι]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}

/-- A connection has symbol `1` exactly when it differs from `f = ∑ᵢ fᵢ` by an element of
nonnegative weight for the adjoint action of `2ρ^∨`. This is the condition on connections in the
Drinfeld–Sokolov normal form. -/
theorem hasOperSymbol_one_iff_sub_mem_layer_zero
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)} :
    HasOperSymbol e A 1 ↔ tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ (∑ i, (e i 1 : 𝔤)) ∈
      ((LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
        (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer 0).baseChange
              B := by
  have hlayer : (π.cocharacter (P.twoWeylCocharacter b)).weightFiltration 𝔤 0 =
      (LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
        (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer 0 := by
    simp only [BialgHom.weightFiltration_def, LieFiltration.ofEigenspaceAd_layer,
      ← BialgHom.adjointWeightSpace_cocharacter_eq_eigenspace,
      BialgHom.adjointWeightSpace_eq_cocharacterWeightSpace, ge_iff_le]
  rw [hasOperSymbol_iff, ← hlayer,
    ← BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff,
    map_sub, LinearEquiv.apply_symm_apply, negSimpleTangent_apply, tmul_sum]
  simp only [Pi.one_apply]

/-- If the roots span the character lattice of the torus, the Lie algebra of the dynamic unipotent
subgroup `U_G(2ρ^∨)`, the sum of the positive weight spaces of `2ρ^∨`, is the sum of its weight
spaces at the integers `≥ 2`, because `2ρ^∨` pairs evenly with all characters. -/
theorem comap_lieSubalgebra_unipotentDefiningHopfIdeal_eq_layer_two (hspan : P.rootSpan ℤ = ⊤) :
    ((π.cocharacter (P.twoWeylCocharacter b)).unipotentDefiningHopfIdeal.lieSubalgebra
        (B := k)).toSubmodule.comap
      (cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap =
        (LieFiltration.ofEigenspaceAd k ((cotangentDualLieEquiv (R := k) (H := H)).symm
        (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).layer 2 := by
  rw [BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule,
    Submodule.comap_map_eq_of_injective (LinearEquiv.injective _),
    LieFiltration.ofEigenspaceAd_layer]
  simp only [← BialgHom.adjointWeightSpace_cocharacter_eq_eigenspace]
  refine le_antisymm (iSup₂_le fun n hn ↦ ?_)
    (iSup₂_le fun n hn ↦ le_iSup₂_of_le n (by omega) le_rfl)
  obtain rfl | hn := (Int.add_one_le_of_lt hn).eq_or_lt
  · rw [BialgHom.adjointWeightSpace_cocharacter]
    refine iSup₂_le fun χ hχ ↦ ?_
    rw [π.adjointWeightSpace_eq_bot_of_rootSpan_eq_top_of_odd_pairing (b := b) hspan
      (by rw [hχ]; decide)]
    exact bot_le
  · exact le_iSup₂_of_le n (by omega) le_rfl

end Fin

section Algebraic

variable [Algebra.FiniteType k H] [Finite ι]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
    e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
  (hspan : P.rootSpan ℤ = ⊤)
include t

/-- The connection with coordinates `q` has symbol `1`, when the vectors `pⱼ` commute with `e₀`. -/
theorem _root_.IsSl2Triple.hasOperSymbol_one_operOfCoords {κ : Type*} [Fintype κ]
    {p : κ → 𝔤} (hp : ∀ j, p j ∈ (ad k 𝔤 e₀).ker) (q : κ → B) :
    HasOperSymbol e (operOfCoords e p q) 1 := by
  rw [hasOperSymbol_one_iff_sub_mem_layer_zero, tangentScalarExtensionEquiv_symm_operOfCoords,
    add_sub_cancel_left]
  exact sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (t.ker_ad_e_le_layer_zero (hp j))

/-- The connection with coordinates `q` is an oper, when the vectors `pⱼ` commute with `e₀`. -/
theorem _root_.IsSl2Triple.isOper_operOfCoords {κ : Type*} [Fintype κ]
    {p : κ → 𝔤} (hp : ∀ j, p j ∈ (ad k 𝔤 e₀).ker) (q : κ → B) :
    IsOper e (operOfCoords e p q) :=
  (t.hasOperSymbol_one_operOfCoords hp q).isOper_iff.mpr fun _ ↦ isUnit_one

include hspan

/-- **The Drinfeld–Sokolov normal form of a normalized oper.** Exactly one point of `N(B)` carries a
connection with symbol `1` into `f + B ⊗ ker (ad e₀)`. -/
theorem _root_.IsSl2Triple.existsUnique_mem_unipotent_pointGauge_sub_mem_ker_ad_e
    (D : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : HasOperSymbol e A 1) :
    ∃! u : WithConv (H →ₐ[k] B),
      u ∈ Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)) ∧
        tangentScalarExtensionEquiv.symm (D.pointGauge u A) - 1 ⊗ₜ (∑ i, (e i 1 : 𝔤)) ∈
          (ad k 𝔤 e₀).ker.baseChange B := by
  have hsm : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.of k H) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k (.of k H))
  have hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸
      (π.cocharacter (P.twoWeylCocharacter b)).unipotentDefiningHopfIdeal.toIdeal)) :=
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      (BialgHom.smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal
        (H := .of k H) (π.cocharacter (P.twoWeylCocharacter b)))).2
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact t.existsUnique_mem_quotientPointsSubgroup_pointGauge_sub_mem_ker_ad_e
    (comap_lieSubalgebra_unipotentDefiningHopfIdeal_eq_layer_two hspan) hJ D
    (hasOperSymbol_one_iff_sub_mem_layer_zero.mp hA)

variable (D : Derivation k B B) {A A' : Derivation k H (Bialgebra.CounitAlgebra k H B)}
  {κ : Type*} [Fintype κ]
  (p : Module.Basis κ k (ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) e₀).ker)

/-- **The Drinfeld–Sokolov normal form of an oper.** For an adjoint root datum and a basis `p` of
the centralizer of `e₀`, every oper on the trivial torsor is carried to the form `f + ∑ⱼ qⱼ pⱼ` by
exactly one element of `T(B) N(B)`, with uniquely determined coefficients `qⱼ ∈ B`. -/
theorem _root_.IsSl2Triple.existsUnique_mem_operGaugeGroup_pointGauge_eq_operOfCoords
    (hA : IsOper e A) :
    ∃! gq : WithConv (H →ₐ[k] B) × (κ → B),
      gq.1 ∈ π.operGaugeGroup b B ∧
        D.pointGauge gq.1 A = operOfCoords e (fun j ↦ (p j : 𝔤)) gq.2 := by
  have key (g : WithConv (H →ₐ[k] B)) (q : κ → B) :
      D.pointGauge g A = operOfCoords e (fun j ↦ (p j : 𝔤)) q ↔
        tangentScalarExtensionEquiv.symm (D.pointGauge g A) - 1 ⊗ₜ (∑ i, (e i 1 : 𝔤)) =
          ∑ j, q j ⊗ₜ[k] (p j : 𝔤) := by
    rw [← tangentScalarExtensionEquiv.symm.injective.eq_iff,
      tangentScalarExtensionEquiv_symm_operOfCoords, sub_eq_iff_eq_add']
  -- First normalize the symbol by a point of the torus, then use the normal form for `N(B)`.
  obtain ⟨s, hs, -⟩ := hA.existsUnique_hasOperSymbol_one D hspan
  obtain ⟨u, ⟨hu, hus⟩, huniq⟩ :=
    t.existsUnique_mem_unipotent_pointGauge_sub_mem_ker_ad_e hspan D hs
  rw [← D.pointGauge_mul] at hus
  obtain ⟨q, hq, hquniq⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p hus
  refine ⟨(u * BialgHom.mapDomain π s, q), ⟨mul_mem (BialgHom.unipotent_le_operGaugeGroup hu)
    (BialgHom.mapDomain_mem_operGaugeGroup b s), (key _ _).mpr hq⟩, ?_⟩
  rintro ⟨g, q'⟩ ⟨hg, hgq⟩
  have hsymbol := t.hasOperSymbol_one_operOfCoords (fun j ↦ (p j).property) q'
  -- Two normalized gauge transforms differ by a point of `N(B)`, which uniqueness identifies.
  have hg' : g * (BialgHom.mapDomain π s)⁻¹ = u := by
    have h : D.pointGauge (g * (BialgHom.mapDomain π s)⁻¹)
        (D.pointGauge (BialgHom.mapDomain π s) A) = D.pointGauge g A := by
      rw [D.pointGauge_mul, D.pointGauge_inv_pointGauge]
    refine huniq _ ⟨(hs.hasOperSymbol_one_pointGauge_iff_mem_unipotent D hspan
      (mul_mem hg (inv_mem (BialgHom.mapDomain_mem_operGaugeGroup b s)))).mp ?_, ?_⟩
    · rwa [h, hgq]
    · rw [h, (key _ _).mp hgq]
      exact sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (p j).property
  obtain rfl : g = u * BialgHom.mapDomain π s := by rw [← hg', inv_mul_cancel_right]
  exact Prod.ext rfl (hquniq q' ((key _ _).mp hgq))

omit [Fintype κ] in
/-- **Opers for an adjoint root datum have no nontrivial automorphisms**: an element of `T(B) N(B)`
that fixes an oper is the identity. -/
theorem _root_.IsSl2Triple.eq_one_of_mem_operGaugeGroup_of_pointGauge_eq_self
    (hA : IsOper e A) {g : WithConv (H →ₐ[k] B)} (hg : g ∈ π.operGaugeGroup b B)
    (h : D.pointGauge g A = A) : g = 1 := by
  obtain ⟨⟨g₀, q⟩, ⟨hg₀, hq⟩, huniq⟩ :=
    t.existsUnique_mem_operGaugeGroup_pointGauge_eq_operOfCoords hspan D
      (Module.Free.chooseBasis k (ad k 𝔤 e₀).ker) hA
  have := huniq (g₀ * g, q) ⟨mul_mem hg₀ hg, by rw [D.pointGauge_mul, h, hq]⟩
  simpa using congrArg Prod.fst this

/-- **The Drinfeld–Sokolov coordinates** of an oper `A` with respect to a basis `p` of the
centralizer of `e₀`: the coefficients `qⱼ` of the only connection `f + ∑ⱼ qⱼ pⱼ` into which `A` is
carried by an element of `T(B) N(B)`. -/
noncomputable def _root_.IsSl2Triple.operCoords (hA : IsOper e A) : κ → B :=
  (t.existsUnique_mem_operGaugeGroup_pointGauge_eq_operOfCoords hspan D p hA).choose.2

/-- An oper is carried to the connection with its coordinates by an element of `T(B) N(B)`. -/
theorem _root_.IsSl2Triple.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords
    (hA : IsOper e A) :
    ∃ g ∈ π.operGaugeGroup b B,
      D.pointGauge g A = operOfCoords e (fun j ↦ (p j : 𝔤)) (t.operCoords hspan D p hA) :=
  ⟨_, (t.existsUnique_mem_operGaugeGroup_pointGauge_eq_operOfCoords hspan D p hA).choose_spec.1⟩

/-- **The characterization of the coordinates**: if an element of `T(B) N(B)` carries an oper to the
connection with coordinates `q`, then `q` are the coordinates of the oper. -/
theorem _root_.IsSl2Triple.operCoords_eq_of_pointGauge_eq (hA : IsOper e A)
    {g : WithConv (H →ₐ[k] B)} (hg : g ∈ π.operGaugeGroup b B) {q : κ → B}
    (h : D.pointGauge g A = operOfCoords e (fun j ↦ (p j : 𝔤)) q) :
    t.operCoords hspan D p hA = q :=
  (congrArg Prod.snd <|
    (t.existsUnique_mem_operGaugeGroup_pointGauge_eq_operOfCoords hspan D p hA).choose_spec.2
      (g, q) ⟨hg, h⟩).symm

/-- The coordinates of the connection with coordinates `q` are `q`. -/
@[simp]
theorem _root_.IsSl2Triple.operCoords_operOfCoords (q : κ → B)
    (hq : IsOper e (operOfCoords e (fun j ↦ (p j : 𝔤)) q)) :
    t.operCoords hspan D p hq = q :=
  t.operCoords_eq_of_pointGauge_eq hspan D p hq (one_mem _) (D.pointGauge_one _)

/-- **Opers are classified by their Drinfeld–Sokolov coordinates**: two opers are related by an
element of `T(B) N(B)` exactly when their coordinates agree. -/
theorem _root_.IsSl2Triple.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq
    (hA : IsOper e A) (hA' : IsOper e A') :
    (∃ g ∈ π.operGaugeGroup b B, D.pointGauge g A = A') ↔
      t.operCoords hspan D p hA = t.operCoords hspan D p hA' := by
  obtain ⟨g', hg', h'⟩ :=
    t.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords hspan D p hA'
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact t.operCoords_eq_of_pointGauge_eq hspan D p hA (mul_mem hg' hg)
      (by rw [D.pointGauge_mul, h'])
  · obtain ⟨g, hg, hgA⟩ :=
      t.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords hspan D p hA
    refine ⟨g'⁻¹ * g, mul_mem (inv_mem hg') hg, ?_⟩
    rw [D.pointGauge_mul, hgA, h, ← h', D.pointGauge_inv_pointGauge]

include t hspan in
/-- The connections with coordinates `q` and `q'` are related by an element of `T(B) N(B)` exactly
when `q = q'`. -/
theorem _root_.IsSl2Triple.exists_mem_operGaugeGroup_pointGauge_operOfCoords_eq_iff {q q' : κ → B} :
    (∃ g ∈ π.operGaugeGroup b B, D.pointGauge g (operOfCoords e (fun j ↦ (p j : 𝔤)) q) =
      operOfCoords e (fun j ↦ (p j : 𝔤)) q') ↔ q = q' := by
  have hp j := (p j).property
  rw [t.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq hspan D p
    (t.isOper_operOfCoords hp q) (t.isOper_operOfCoords hp q'), t.operCoords_operOfCoords,
    t.operCoords_operOfCoords]

/-- Gauge transformations by elements of `T(B) N(B)` do not change the coordinates. -/
@[simp]
theorem _root_.IsSl2Triple.operCoords_pointGauge {g : WithConv (H →ₐ[k] B)}
    (hg : g ∈ π.operGaugeGroup b B) (hA : IsOper e A) (hgA : IsOper e (D.pointGauge g A)) :
    t.operCoords hspan D p hgA = t.operCoords hspan D p hA :=
  ((t.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq hspan D p hA hgA).mp
    ⟨g, hg, rfl⟩).symm

/-- **The coordinates are natural in the differential algebra**: along an algebra map `φ : B → C`
which intertwines the derivations, the coordinates of the base change of an oper are the images of
its coordinates. -/
theorem _root_.IsSl2Triple.operCoords_mapValue {C : Type*} [CommRing C] [Algebra k C]
    (φ : B →ₐ[k] C) (D' : Derivation k C C) (hφ : ∀ x, D' (φ x) = φ (D x)) (hA : IsOper e A)
    (hφA : IsOper e (Derivation.mapValue φ A)) :
    t.operCoords hspan D' p hφA = φ ∘ t.operCoords hspan D p hA := by
  obtain ⟨g, hg, h⟩ :=
    t.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords hspan D p hA
  refine t.operCoords_eq_of_pointGauge_eq hspan D' p hφA (BialgHom.operGaugeGroup_le_comap φ hg) ?_
  rw [← mapValue_pointGauge D φ D' hφ, h, mapValue_operOfCoords]

/-- **Descent of opers along an algebra map** `φ : B → C` which intertwines the derivations: an oper
over `C` is carried by an element of `T(C) N(C)` to the base change of an oper over `B` exactly when
its coordinates lie in the image of `φ`. -/
theorem _root_.IsSl2Triple.exists_pointGauge_eq_mapValue_iff {C : Type*} [CommRing C] [Algebra k C]
    (φ : B →ₐ[k] C) (D' : Derivation k C C) (hφ : ∀ x, D' (φ x) = φ (D x))
    {A : Derivation k H (Bialgebra.CounitAlgebra k H C)} (hA : IsOper e A) :
    (∃ g ∈ π.operGaugeGroup b C, ∃ A₀ : Derivation k H (Bialgebra.CounitAlgebra k H B),
        IsOper e A₀ ∧ D'.pointGauge g A = Derivation.mapValue φ A₀) ↔
      ∀ j, t.operCoords hspan D' p hA j ∈ Set.range φ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, hg, A₀, hA₀, h⟩ j
    rw [(t.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq hspan D' p hA
      (hA₀.mapValue φ)).mp ⟨g, hg, h⟩, t.operCoords_mapValue hspan D p φ D' hφ hA₀]
    exact ⟨_, rfl⟩
  · choose q hq using h
    obtain ⟨g, hg, h⟩ :=
      t.exists_mem_operGaugeGroup_pointGauge_eq_operOfCoords_operCoords hspan D' p hA
    refine ⟨g, hg, _, t.isOper_operOfCoords (fun j ↦ (p j).property) q, ?_⟩
    rw [h, mapValue_operOfCoords, ← funext hq, Function.comp_def]

omit [Fintype κ] in
include t hspan in
/-- Along an injective algebra map `φ : B → C` which intertwines the derivations, two opers over `B`
are related by an element of `T(C) N(C)` exactly when they are related by an element of
`T(B) N(B)`. -/
theorem _root_.IsSl2Triple.exists_pointGauge_mapValue_eq_mapValue_iff {C : Type*} [CommRing C]
    [Algebra k C] {φ : B →ₐ[k] C} (hinj : Function.Injective φ) (D' : Derivation k C C)
    (hφ : ∀ x, D' (φ x) = φ (D x)) (hA : IsOper e A) (hA' : IsOper e A') :
    (∃ g ∈ π.operGaugeGroup b C,
        D'.pointGauge g (Derivation.mapValue φ A) = Derivation.mapValue φ A') ↔
      ∃ g ∈ π.operGaugeGroup b B, D.pointGauge g A = A' := by
  let p := Module.finBasis k (ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) e₀).ker
  rw [t.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq hspan D' p (hA.mapValue φ)
      (hA'.mapValue φ),
    t.exists_mem_operGaugeGroup_pointGauge_eq_iff_operCoords_eq hspan D p hA hA',
    t.operCoords_mapValue hspan D p φ D' hφ hA, t.operCoords_mapValue hspan D p φ D' hφ hA',
    hinj.comp_left.eq_iff]

end Algebraic

end NormalForm

end Derivation
