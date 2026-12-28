/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Algebroid
public import TauCeti.Algebra.AlgebraicGroup.Oper.Isomonodromy
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Deformation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Tangent

/-!
# First-order deformations of an oper and source-fixed isomorphisms

Let `D + A` be a connection on the trivial `G`-torsor over a differential algebra `B` with oper
symbol `ψ`, for instance an oper, as in `TauCeti.Algebra.AlgebraicGroup.Oper.Basic`. This file
describes the first-order deformations of `A` with the constant symbol `ψ`, and the first-order
gauge transformations from `A` to them, both up to the action of `N = U_G(2ρ^∨)`. Everything takes
place over the dual numbers `B[ε]`, with `D` extended coefficientwise.

* A **first-order deformation** of the oper (`Derivation.operDeformations`) is a connection over
  `B[ε]` that reduces to `A` modulo `ε` and has the constant symbol `ψ`. Two of them are equivalent
  when a point of `N(B[ε])` over the identity carries one to the other. The deformations are the
  `A + ε C` with `C ∈ 𝔟 ⊗ B`, and up to equivalence they are the cokernel of
  `∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B` (`Derivation.HasOperSymbol.operDeformationEquiv`).
* A **source-fixed first-order isomorphism** (`Derivation.operArrows`) is a point `g ∈ G(B[ε])` over
  the identity, not necessarily in `N`, that carries the constant connection `A` to a connection
  with the constant symbol `ψ`. Two of them are equivalent when they differ by a point of `N(B[ε])`
  on the left, which is in particular an isomorphism of the targets as opers; points of the torus
  can also give such isomorphisms, but are not used here. They are the `1 + ε x` with
  `∇_ad x ∈ 𝔟 ⊗ B`, and up to equivalence they are the kernel of `∇_ad : (𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B`
  (`Derivation.HasOperSymbol.operArrowEquiv`).
* The target of `g` is the deformation `g · A` (`Derivation.operArrowTarget`). Under the two
  identifications the target map becomes the anchor `x ↦ -∇_ad x`
  (`Derivation.HasOperSymbol.operDeformationEquiv_operArrowTarget`).

For `ψ = 1` the source-fixed isomorphisms are the arrows over `B[ε]` of the groupoid
`Derivation.NormalizedOperIsomonodromyGroupoid` that start at the constant deformation of `A` and
whose gauge transformation is the identity modulo `ε`
(`Derivation.HasOperSymbol.sigmaHomEquivOperArrows`). When the roots span the character lattice of
the torus, every oper can be normalized to have symbol `1`, and normalized opers are isomorphic as
opers exactly when a point of `N` relates them, see
`TauCeti.Algebra.AlgebraicGroup.Oper.Normalization`.

The bijections are statements about sets. The bracket on sections of the algebroid is not
constructed here.

## Main definitions

* `Derivation.operDeformations`, `Derivation.operDeformationSetoid`: deformations of an oper.
* `Derivation.operArrows`, `Derivation.operArrowSetoid`: source-fixed first-order isomorphisms.
* `Derivation.operArrowTarget`: the target map.
* `Derivation.HasOperSymbol.sigmaHomEquivOperArrows`: the comparison with the isomonodromy groupoid.
* `Derivation.HasOperSymbol.operDeformationEquiv`, `Derivation.HasOperSymbol.operArrowEquiv`: the
  two classifications.

## Main results

* `Derivation.HasOperSymbol.operDeformationEquiv_operArrowTarget`: the target map is the anchor.
* `Derivation.HasOperSymbol.cokerForget_operDeformationEquiv_mk`: comparison with the deformations
  of the underlying connection, `Derivation.deformationEquiv`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.1 and §4.2, equations (4.2)
  and (4.3).
-/

public section

open CategoryTheory TauCeti RootPairing WithConv TrivSqZeroExt DualNumber

namespace Derivation

universe u v w x

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra R B]

/-- The Lie algebra `𝔟 ⊗ B` of the dynamic parabolic subgroup of `2ρ^∨`, as an `R`-module. -/
local notation "𝔟" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (Cocharacter.parabolicDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

/-- The Lie algebra `𝔫 ⊗ B` of the dynamic unipotent subgroup of `2ρ^∨`, as an `R`-module. -/
local notation "𝔫" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (BialgHom.unipotentDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

section Sets

variable (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))
  (D : Derivation R B B)
  (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (ψ : b.support → B)

/-- **The first-order deformations of an oper** `D + A` with symbol `ψ`, before gauge equivalence:
the connections over `B[ε]` that reduce to `A` modulo `ε` and have the constant symbol `ψ`. -/
def operDeformations : Set (Derivation R H (Bialgebra.CounitAlgebra R H B[ε])) :=
  {d | d ∈ dualNumberLifts H A ∧ HasOperSymbol e d fun i ↦ inl (ψ i)}

/-- **The source-fixed first-order isomorphisms from an oper** `D + A` with symbol `ψ`: the points
`g ∈ G(B[ε])` over the identity that carry the constant connection `A` to a connection with the
constant symbol `ψ`. They need not lie in `N`. -/
def operArrows : Set (WithConv (H →ₐ[R] B[ε])) :=
  {g | g ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker ∧
    HasOperSymbol e (D.mapCoeffsToDualNumber.pointGauge g (mapValue (inlAlgHom R B B) A))
      fun i ↦ inl (ψ i)}

/-- **Equivalence of first-order deformations of an oper**: a point of `N(B[ε])` over the identity
carries one to the other. -/
noncomputable def operDeformationSetoid : Setoid (operDeformations e A ψ) :=
  letI := D.mapCoeffsToDualNumber.pointGaugeMulAction (H := H)
  Setoid.comap Subtype.val (MulAction.orbitRel
    ↥(Cocharacter.unipotent B[ε] (π.cocharacter (P.twoWeylCocharacter b)) ⊓
      (AlgHom.mapValue (H := H) (fstHom R B B)).ker) _)

/-- **Equivalence of source-fixed isomorphisms**: they differ by a point of `N(B[ε])` on the left.
Such a point is in particular an isomorphism of their targets as opers. -/
noncomputable def operArrowSetoid : Setoid (operArrows e D A ψ) :=
  (QuotientGroup.rightRel
    (Cocharacter.unipotent B[ε] (π.cocharacter (P.twoWeylCocharacter b)))).comap Subtype.val

variable {e D A ψ}

/-- The definition of `Derivation.operDeformations`. -/
@[simp]
theorem mem_operDeformations_iff {d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} :
    d ∈ operDeformations e A ψ ↔
      d ∈ dualNumberLifts H A ∧ HasOperSymbol e d fun i ↦ inl (ψ i) :=
  Iff.rfl

/-- The definition of `Derivation.operArrows`. -/
@[simp]
theorem mem_operArrows_iff {g : WithConv (H →ₐ[R] B[ε])} :
    g ∈ operArrows e D A ψ ↔ g ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker ∧
      HasOperSymbol e (D.mapCoeffsToDualNumber.pointGauge g (mapValue (inlAlgHom R B B) A))
        fun i ↦ inl (ψ i) :=
  Iff.rfl

/-- Two deformations of an oper are equivalent exactly when a point of `N(B[ε])` over the identity
carries the first to the second. -/
theorem operDeformationSetoid_apply {d d' : operDeformations e A ψ} :
    operDeformationSetoid e D A ψ d d' ↔
      ∃ u ∈ Cocharacter.unipotent B[ε] (π.cocharacter (P.twoWeylCocharacter b)),
        u ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker ∧
          D.mapCoeffsToDualNumber.pointGauge u d = d' := by
  let := D.mapCoeffsToDualNumber.pointGaugeMulAction (H := H)
  rw [operDeformationSetoid, Setoid.comap_rel, Setoid.comm', MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  simp only [Subtype.exists, exists_prop, Subgroup.mk_smul, pointGauge_smul_def, Subgroup.mem_inf,
    and_assoc]

/-- Two source-fixed isomorphisms `g` and `g'` are equivalent exactly when `g' g⁻¹ ∈ N(B[ε])`. -/
theorem operArrowSetoid_apply {g g' : operArrows e D A ψ} :
    operArrowSetoid e D A ψ g g' ↔ g'.val * g.val⁻¹ ∈
      Cocharacter.unipotent B[ε] (π.cocharacter (P.twoWeylCocharacter b)) := by
  rw [operArrowSetoid, Setoid.comap_rel, QuotientGroup.rightRel_apply]

/-- The source-fixed isomorphisms `1 + ε x` and `1 + ε y` are equivalent exactly when
`x - y ∈ 𝔫 ⊗ B`. -/
theorem operArrowSetoid_iff_sub_mem {g g' : operArrows e D A ψ}
    {x y : Derivation R H (Bialgebra.CounitAlgebra R H B)} (hx : x.dualNumberPoint = g.val)
    (hy : y.dualNumberPoint = g'.val) : operArrowSetoid e D A ψ g g' ↔ x - y ∈ 𝔫 := by
  rw [Setoid.comm', operArrowSetoid_apply, ← hx, ← hy, ← dualNumberPoint_sub,
    BialgHom.dualNumberPoint_mem_unipotent_iff, Submodule.restrictScalars_mem,
    LieSubalgebra.mem_toSubmodule]

/-- The deformation `A + ε C` of the connection of an oper is a deformation of the oper exactly when
`C ∈ 𝔟 ⊗ B`. -/
theorem HasOperSymbol.dualNumberTangentEquiv_mem_operDeformations_iff (h : HasOperSymbol e A ψ)
    {C : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    dualNumberTangentEquiv (A, C) ∈ operDeformations e A ψ ↔ C ∈ 𝔟 := by
  rw [mem_operDeformations_iff, and_iff_right (dualNumberTangentEquiv_mem_dualNumberLifts A C),
    hasOperSymbol_dualNumberTangentEquiv_inl_iff, and_iff_right h, Submodule.restrictScalars_mem,
    LieSubalgebra.mem_toSubmodule]

/-- The first-order part of a deformation of an oper lies in `𝔟 ⊗ B`. -/
theorem mapValueLinear_sndHom_mem_of_mem_operDeformations
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} (hd : d ∈ operDeformations e A ψ) :
    mapValueLinear ((sndHom B B).restrictScalars R) d ∈ 𝔟 := by
  obtain ⟨h, hd⟩ := mem_operDeformations_iff.mp hd
  rw [← dualNumberTangentEquiv_mapValueLinear_sndHom_of_mem_dualNumberLifts h] at hd
  exact ((hasOperSymbol_dualNumberTangentEquiv_inl_iff e).mp hd).2

/-- The point `1 + ε x` is a source-fixed isomorphism from an oper `D + A` exactly when
`∇_ad x ∈ 𝔟 ⊗ B`. -/
theorem HasOperSymbol.dualNumberPoint_mem_operArrows_iff (h : HasOperSymbol e A ψ)
    {x : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    x.dualNumberPoint ∈ operArrows e D A ψ ↔ D.adConnection A x ∈ 𝔟 := by
  rw [mem_operArrows_iff, and_iff_right (mem_ker_mapValue_fstHom_iff.mpr ⟨x, rfl⟩),
    ← dualNumberTangentEquiv_mk_zero, h.hasOperSymbol_pointGauge_dualNumberPoint_iff, zero_sub,
    neg_mem_iff]

/-- The target of a source-fixed isomorphism from an oper is a deformation of the oper. -/
theorem pointGauge_mem_operDeformations {g : WithConv (H →ₐ[R] B[ε])}
    (hg : g ∈ operArrows e D A ψ) :
    D.mapCoeffsToDualNumber.pointGauge g (mapValue (inlAlgHom R B B) A) ∈
      operDeformations e A ψ := by
  obtain ⟨hg1, hg⟩ := mem_operArrows_iff.mp hg
  refine mem_operDeformations_iff.mpr ⟨?_, hg⟩
  obtain ⟨x, rfl⟩ := mem_ker_mapValue_fstHom_iff.mp hg1
  rw [← dualNumberTangentEquiv_mk_zero, pointGauge_dualNumberPoint_dualNumberTangentEquiv]
  exact dualNumberTangentEquiv_mem_dualNumberLifts _ _

variable (e D A ψ) in
/-- **The target map** from the source-fixed isomorphisms from an oper to its deformations, both up
to equivalence: `g` is sent to the gauge transform by `g` of the constant connection `A`. -/
noncomputable def operArrowTarget :
    Quotient (operArrowSetoid e D A ψ) → Quotient (operDeformationSetoid e D A ψ) :=
  Quotient.map (fun g ↦ ⟨_, pointGauge_mem_operDeformations g.property⟩) fun g g' hg ↦
    operDeformationSetoid_apply.mpr ⟨_, operArrowSetoid_apply.mp hg,
      mul_mem (mem_operArrows_iff.mp g'.property).1
        (inv_mem (mem_operArrows_iff.mp g.property).1),
      by rw [← pointGauge_mul, inv_mul_cancel_right]⟩

/-- The target of the class of `g` is the class of the gauge transform by `g`. -/
@[simp]
theorem operArrowTarget_mk (g : operArrows e D A ψ) :
    operArrowTarget e D A ψ ⟦g⟧ = ⟦⟨_, pointGauge_mem_operDeformations g.property⟩⟧ :=
  (rfl)

end Sets

section Groupoid

variable {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  (D : Derivation R B B)
  {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- Over the dual numbers, the constant symbol of a normalized oper is the symbol `1`. -/
theorem hasOperSymbol_inl_one_iff {A' : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} :
    HasOperSymbol e A' (fun i ↦ inl ((1 : b.support → B) i)) ↔ HasOperSymbol e A' 1 := by
  simp only [Pi.one_apply, inl_one, Pi.one_def]

/-- The constant deformation of a normalized oper, as a normalized oper over the dual numbers. -/
noncomputable def HasOperSymbol.constDualNumber (h : HasOperSymbol e A 1) :
    {A' : Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) // HasOperSymbol e A' 1} :=
  ⟨Derivation.mapValue (inlAlgHom R B B) A,
    hasOperSymbol_inl_one_iff.mp (h.mapValue (inlAlgHom R B B))⟩

/-- The connection of the constant deformation is `A` with constant coefficients. -/
@[simp]
theorem HasOperSymbol.coe_constDualNumber (h : HasOperSymbol e A 1) :
    (h.constDualNumber : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])) =
      Derivation.mapValue (inlAlgHom R B B) A :=
  (rfl)

/-- The gauge transformation of an arrow that starts at the constant deformation of `A` carries the
constant connection `A` to the target of the arrow. -/
theorem HasOperSymbol.pointGauge_gauge_mapValue (h : HasOperSymbol e A 1)
    {A' : {A' : Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) // HasOperSymbol e A' 1}}
    (f : IsomonodromyGroupoid.objEquiv D.mapCoeffsToDualNumber Subtype.val h.constDualNumber ⟶
      IsomonodromyGroupoid.objEquiv D.mapCoeffsToDualNumber Subtype.val A') :
    D.mapCoeffsToDualNumber.pointGauge (IsomonodromyGroupoid.gauge f)
      (Derivation.mapValue (inlAlgHom R B B) A) = A'.val := by
  simpa only [Equiv.symm_apply_apply, coe_constDualNumber] using
    IsomonodromyGroupoid.pointGauge_gauge f

/-- **Source-fixed isomorphisms are the arrows of the isomonodromy groupoid** of normalized opers
over the dual numbers that start at the constant deformation of `A` and whose gauge transformation
is the identity modulo `ε`: such an arrow is determined by its gauge transformation, and so is its
target. -/
noncomputable def HasOperSymbol.sigmaHomEquivOperArrows (h : HasOperSymbol e A 1) :
    (Σ A' : {A' : Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) // HasOperSymbol e A' 1},
        {f : IsomonodromyGroupoid.objEquiv D.mapCoeffsToDualNumber Subtype.val h.constDualNumber ⟶
            IsomonodromyGroupoid.objEquiv D.mapCoeffsToDualNumber Subtype.val A' //
          IsomonodromyGroupoid.gauge f ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker}) ≃
      operArrows e D A 1 :=
  .ofBijective
    (fun x ↦ ⟨IsomonodromyGroupoid.gauge x.2.val, mem_operArrows_iff.mpr ⟨x.2.property, by
      rw [h.pointGauge_gauge_mapValue D, hasOperSymbol_inl_one_iff]
      exact x.1.property⟩⟩) <| by
    refine ⟨fun ⟨A₁, f₁, _⟩ ⟨A₂, f₂, _⟩ hff ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have hg : IsomonodromyGroupoid.gauge f₁ = IsomonodromyGroupoid.gauge f₂ :=
        congrArg Subtype.val hff
      obtain rfl : A₁ = A₂ := Subtype.ext <| by
        rw [← h.pointGauge_gauge_mapValue D f₁, ← h.pointGauge_gauge_mapValue D f₂, hg]
      obtain rfl := IsomonodromyGroupoid.hom_ext hg
      rfl
    · obtain ⟨hg1, hg⟩ := mem_operArrows_iff.mp hg
      exact ⟨⟨⟨_, hasOperSymbol_inl_one_iff.mp hg⟩, IsomonodromyGroupoid.homMk g (by simp), by
        rwa [IsomonodromyGroupoid.gauge_homMk]⟩,
        Subtype.ext (IsomonodromyGroupoid.gauge_homMk _ _)⟩

/-- The source-fixed isomorphism of an arrow is its gauge transformation. -/
@[simp]
theorem HasOperSymbol.coe_sigmaHomEquivOperArrows_apply (h : HasOperSymbol e A 1)
    (x : Σ A' : {A' : Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) // HasOperSymbol e A' 1},
        {f : IsomonodromyGroupoid.objEquiv D.mapCoeffsToDualNumber Subtype.val h.constDualNumber ⟶
            IsomonodromyGroupoid.objEquiv D.mapCoeffsToDualNumber Subtype.val A' //
          IsomonodromyGroupoid.gauge f ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker}) :
    (h.sigmaHomEquivOperArrows D x : WithConv (H →ₐ[R] B[ε])) =
      IsomonodromyGroupoid.gauge x.2.val :=
  (rfl)

/-- The gauge transformation of the arrow of a source-fixed isomorphism `g` is `g`. -/
@[simp]
theorem HasOperSymbol.gauge_sigmaHomEquivOperArrows_symm_apply (h : HasOperSymbol e A 1)
    (g : operArrows e D A 1) :
    IsomonodromyGroupoid.gauge ((h.sigmaHomEquivOperArrows D).symm g).2.val = g.val := by
  rw [← coe_sigmaHomEquivOperArrows_apply, Equiv.apply_symm_apply]

/-- The target of the arrow of a source-fixed isomorphism `g` is the gauge transform by `g` of the
constant connection `A`. -/
@[simp]
theorem HasOperSymbol.coe_sigmaHomEquivOperArrows_symm_apply_fst (h : HasOperSymbol e A 1)
    (g : operArrows e D A 1) :
    (((h.sigmaHomEquivOperArrows D).symm g).1 : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])) =
      D.mapCoeffsToDualNumber.pointGauge g.val (Derivation.mapValue (inlAlgHom R B B) A) := by
  rw [← h.pointGauge_gauge_mapValue D ((h.sigmaHomEquivOperArrows D).symm g).2.val,
    gauge_sigmaHomEquivOperArrows_symm_apply]

end Groupoid

section Classification

variable {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  (D : Derivation R B B)
  {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} {ψ : b.support → B}
  (hodd : ∀ χ : Multiplicative M,
    DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
      Derivation.adjointWeightSpace π χ = ⊥)

/-- **Equivalence of first-order deformations of an oper**, in terms of their first-order parts: two
deformations are equivalent exactly when these differ by an element of the image of
`∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B`. -/
theorem HasOperSymbol.operDeformationSetoid_iff_sub_mem_range (h : HasOperSymbol e A ψ)
    {d d' : operDeformations e A ψ} :
    operDeformationSetoid e D A ψ d d' ↔
      (⟨_, mapValueLinear_sndHom_mem_of_mem_operDeformations d.property⟩ -
        ⟨_, mapValueLinear_sndHom_mem_of_mem_operDeformations d'.property⟩ : 𝔟) ∈
          LinearMap.range (h.unipotentAdConnection D hodd) := by
  have hl {x} := D.pointGauge_dualNumberPoint_eq_iff (x := x)
    (mem_operDeformations_iff.mp d.property).1 (mem_operDeformations_iff.mp d'.property).1
  rw [operDeformationSetoid_apply, LinearMap.mem_range, Subtype.exists]
  simp only [Subtype.ext_iff, coe_unipotentAdConnection_apply, exists_prop]
  constructor
  · rintro ⟨u, hu, hu1, hud⟩
    obtain ⟨x, rfl⟩ := mem_ker_mapValue_fstHom_iff.mp hu1
    exact ⟨x, (BialgHom.dualNumberPoint_mem_unipotent_iff _).mp hu, hl.mp hud⟩
  · rintro ⟨x, hx, hxd⟩
    exact ⟨_, (BialgHom.dualNumberPoint_mem_unipotent_iff _).mpr hx,
      mem_ker_mapValue_fstHom_iff.mpr ⟨x, rfl⟩, hl.mpr hxd⟩

/-- **First-order deformations of an oper.** Taking the first-order part `C` of `A + ε C` identifies
the first-order deformations of an oper `D + A`, up to equivalence, with the cokernel of
`∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B`. -/
noncomputable def HasOperSymbol.operDeformationEquiv (h : HasOperSymbol e A ψ) :
    Quotient (operDeformationSetoid e D A ψ) ≃
      𝔟 ⧸ LinearMap.range (h.unipotentAdConnection D hodd) :=
  (Quotient.congrRight fun _ _ ↦ (h.operDeformationSetoid_iff_sub_mem_range D hodd).trans
      (Submodule.Quotient.eq _).symm).trans
    (Setoid.quotientKerEquivOfSurjective
      (fun d : operDeformations e A ψ ↦ Submodule.Quotient.mk
        ⟨_, mapValueLinear_sndHom_mem_of_mem_operDeformations d.property⟩)
      (Submodule.Quotient.mk_surjective _ |>.forall.mpr fun C ↦
        ⟨⟨_, h.dualNumberTangentEquiv_mem_operDeformations_iff.mpr C.property⟩, by simp⟩))

/-- The class of a deformation is the class of its first-order part. -/
@[simp]
theorem HasOperSymbol.operDeformationEquiv_mk (h : HasOperSymbol e A ψ)
    (d : operDeformations e A ψ) :
    h.operDeformationEquiv D hodd ⟦d⟧ = Submodule.Quotient.mk
      ⟨_, mapValueLinear_sndHom_mem_of_mem_operDeformations d.property⟩ :=
  (rfl)

/-- The deformation with first-order part `C ∈ 𝔟 ⊗ B` is the class of `A + ε C`. -/
@[simp]
theorem HasOperSymbol.operDeformationEquiv_symm_mk (h : HasOperSymbol e A ψ) (C : 𝔟) :
    (h.operDeformationEquiv D hodd).symm (Submodule.Quotient.mk C) =
      ⟦⟨dualNumberTangentEquiv (A, C.val),
        h.dualNumberTangentEquiv_mem_operDeformations_iff.mpr C.property⟩⟧ := by
  rw [Equiv.symm_apply_eq, operDeformationEquiv_mk]
  simp

/-- **Forgetting the oper structure of a deformation** is the map of cokernels induced by the
inclusion `𝔟 ⊆ 𝔤`: the class of the underlying deformation of the connection in the cokernel of
`∇_ad` on `𝔤 ⊗ B` is the image of the class of the deformation of the oper. -/
theorem HasOperSymbol.cokerForget_operDeformationEquiv_mk (h : HasOperSymbol e A ψ)
    (d : operDeformations e A ψ) :
    h.cokerForget D hodd (h.operDeformationEquiv D hodd ⟦d⟧) =
      D.deformationEquiv A ⟦⟨d.val, (mem_operDeformations_iff.mp d.property).1⟩⟧ := by
  rw [operDeformationEquiv_mk, cokerForget_mk, deformationEquiv_mk]

/-- **Source-fixed first-order isomorphisms of opers with constant symbol, modulo `N`.**
Sending `1 + ε x` to the class of `x` identifies the source-fixed first-order isomorphisms from an
oper `D + A`, up to equivalence, with the kernel of `∇_ad : (𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B`. -/
noncomputable def HasOperSymbol.operArrowEquiv (h : HasOperSymbol e A ψ) :
    Quotient (operArrowSetoid e D A ψ) ≃ LinearMap.ker (h.quotientAdConnection D hodd) :=
  let T (g : operArrows e D A ψ) : Derivation R H (Bialgebra.CounitAlgebra R H B) :=
    ((derivationMulEquivKerMapValueFstHom R H B).symm
      ⟨g.val, (mem_operArrows_iff.mp g.property).1⟩).toAdd
  have hT (g : operArrows e D A ψ) : (T g).dualNumberPoint = g.val :=
    dualNumberPoint_derivationMulEquivKerMapValueFstHom_symm_apply _
  have hTmem (g : operArrows e D A ψ) : D.adConnection A (T g) ∈ 𝔟 :=
    h.dualNumberPoint_mem_operArrows_iff.mp ((hT g).symm ▸ g.property)
  (Quotient.congrRight fun g g' ↦ by
      rw [operArrowSetoid_iff_sub_mem (hT g) (hT g'), Setoid.ker_def, Subtype.mk.injEq,
        Submodule.Quotient.eq]).trans
    (Setoid.quotientKerEquivOfSurjective
      (fun g ↦ ⟨Submodule.Quotient.mk (T g),
        (h.mk_mem_ker_quotientAdConnection_iff D hodd).mpr (hTmem g)⟩) <| by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        refine ⟨⟨x.dualNumberPoint, h.dualNumberPoint_mem_operArrows_iff.mpr
          ((h.mk_mem_ker_quotientAdConnection_iff D hodd).mp hy)⟩, ?_⟩
        exact Subtype.ext (congrArg Submodule.Quotient.mk (dualNumberPoint_injective (hT _))))

/-- The class of the source-fixed isomorphism `1 + ε x` is the class of `x`. -/
@[simp]
theorem HasOperSymbol.operArrowEquiv_mk_dualNumberPoint (h : HasOperSymbol e A ψ)
    {x : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hx : x.dualNumberPoint ∈ operArrows e D A ψ) :
    h.operArrowEquiv D hodd ⟦⟨x.dualNumberPoint, hx⟩⟧ =
      ⟨Submodule.Quotient.mk x, (h.mk_mem_ker_quotientAdConnection_iff D hodd).mpr
        (h.dualNumberPoint_mem_operArrows_iff.mp hx)⟩ :=
  Subtype.ext <| congrArg Submodule.Quotient.mk <| dualNumberPoint_injective <|
    dualNumberPoint_derivationMulEquivKerMapValueFstHom_symm_apply _

/-- The source-fixed isomorphism of the class of `x`, which has `∇_ad x ∈ 𝔟 ⊗ B`, is that of
`1 + ε x`. -/
@[simp]
theorem HasOperSymbol.operArrowEquiv_symm_mk (h : HasOperSymbol e A ψ)
    {x : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hx : Submodule.Quotient.mk x ∈ LinearMap.ker (h.quotientAdConnection D hodd)) :
    (h.operArrowEquiv D hodd).symm ⟨Submodule.Quotient.mk x, hx⟩ =
      ⟦⟨x.dualNumberPoint, h.dualNumberPoint_mem_operArrows_iff.mpr
        ((h.mk_mem_ker_quotientAdConnection_iff D hodd).mp hx)⟩⟧ := by
  rw [Equiv.symm_apply_eq, operArrowEquiv_mk_dualNumberPoint]

/-- **The target differentiation is the anchor**: under the identifications of source-fixed
isomorphisms and of deformations of an oper with the kernel and the cokernel of `∇_ad`, the target
map is `x ↦ -∇_ad x`. -/
theorem HasOperSymbol.operDeformationEquiv_operArrowTarget (h : HasOperSymbol e A ψ)
    (q : Quotient (operArrowSetoid e D A ψ)) :
    h.operDeformationEquiv D hodd (operArrowTarget e D A ψ q) =
      h.operAnchor D hodd (h.operArrowEquiv D hodd q) := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.exists_rep q
  obtain ⟨x, rfl⟩ := mem_ker_mapValue_fstHom_iff.mp (mem_operArrows_iff.mp hg).1
  rw [operArrowEquiv_mk_dualNumberPoint, operAnchor_mk, operArrowTarget_mk,
    operDeformationEquiv_mk]
  refine congrArg _ (Subtype.ext ?_)
  simp [← dualNumberTangentEquiv_mk_zero]

end Classification

end Derivation
