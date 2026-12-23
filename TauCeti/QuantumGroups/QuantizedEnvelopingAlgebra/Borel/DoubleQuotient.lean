/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.Double

/-!
# The quantized enveloping algebra as a quotient of the double of its Borel subalgebras

For a Cartan datum `D` and `q ≠ 0`, let `φ` be the Borel pairing of the Borel subalgebras
`B₊ = ⟨Eᵢ, K_y⟩` and `B₋ = ⟨Fᵢ, K_y⟩` of `U = U_q(D)`, with norms `γᵢ = (qᵢ⁻¹ - qᵢ)⁻¹` and a toral
bicharacter `β` satisfying `β(dᵢhᵢ, y) = β(y, dᵢhᵢ) = q^(-⟨αᵢ, y⟩)`. The generator map
`TauCeti.QuantizedEnvelopingAlgebra.borelDoubleHom` from the double `D_φ(B₊, B₋)` to `U` is
surjective and sends both copies `K_y ⊗ 1` and `1 ⊗ K_y` of the torus to `K_y`. This file shows
that these identifications are all it makes: the induced map

`D_φ(B₊, B₋) / (K_y ⊗ 1 = 1 ⊗ K_y) → U`, `a ⊗ b ↦ a b`,

is an isomorphism of algebras. Its inverse is given on generators, `Eᵢ ↦ Eᵢ ⊗ 1`, `Fᵢ ↦ 1 ⊗ Fᵢ`
and `K_y ↦ K_y ⊗ 1`: the relations of `U` hold in the quotient by the relations of the double, and
the radical relations hold because they already do in `B₊` and in `B₋`.

The isomorphism is one of algebras; no coproduct on the double is considered.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.BorelDoubleQuotient`: the double of the Borel pairing with
  the two copies of the torus identified.
* `TauCeti.QuantizedEnvelopingAlgebra.borelDoubleQuotientEquiv`: the algebra isomorphism of
  `BorelDoubleQuotient` with `U`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.borelDoubleQuotientEquiv_mk`: composed with the quotient
  map, the isomorphism is the generator map `borelDoubleHom`.
* `TauCeti.QuantizedEnvelopingAlgebra.borelDoubleQuotientEquiv_symm_e`,
  `borelDoubleQuotientEquiv_symm_f`, `borelDoubleQuotientEquiv_symm_k`: the inverse on the
  generators of `U`.

## Conventions

A `SkewHopfPairing` satisfies `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)`, and the cross rule of its double
is `Σ φ(a₁, b₁) b₂ a₂ = Σ a₁ b₁ φ(a₂, b₂)`. The other common convention, with the same coproducts,
is a pairing with `⟨a a', b⟩ = Σ ⟨a, b₁⟩ ⟨a', b₂⟩` and the cross rule
`Σ ⟨a₁, b₁⟩ a₂ b₂ = Σ ⟨a₂, b₂⟩ b₁ a₁`. The two are related by `⟨a, b⟩ = φ(a, S b)`, the convolution
inverse of `φ` (`TauCeti.SkewHopfPairing.convPairingInv`). This replaces the norms by
`(qᵢ - qᵢ⁻¹)⁻¹` and `β` by `β⁻¹`, whose values are `q^⟨αᵢ, y⟩`, and the cross rules are equivalent,
so both conventions give the same double.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 6.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

open SkewHopfPairing

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hq : q ≠ 0) (β : AddChar Y (AddChar Y K))
  (hβl : ∀ i y, β (D.simpleTorus i) y = q ^ (-D.pairing (D.root i) y))
  (hβr : ∀ i y, β y (D.simpleTorus i) = q ^ (-D.pairing (D.root i) y))

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "γ₀" => fun i ↦ ((q ^ D.symmetrizer i)⁻¹ - q ^ D.symmetrizer i)⁻¹
local notation "φ₀" => borelSkewHopfPairing hq γ₀ β hβl hβr

/-- The relation identifying the two copies `K_y ⊗ 1` and `1 ⊗ K_y` of the torus in the double of
the Borel pairing. -/
inductive BorelDoubleRel : Double φ₀ → Double φ₀ → Prop
  | k (y : Y) : BorelDoubleRel (Double.includeA ⟨k D q y, k_mem_positiveBorel D q y⟩)
      (Double.includeB ⟨k D q y, k_mem_negativeBorel D q y⟩)

/-- The **torus-amalgamated double** `D_φ(B₊, B₋) / (K_y ⊗ 1 = 1 ⊗ K_y)` of the Borel subalgebras,
for the Borel pairing with norms `γᵢ = (qᵢ⁻¹ - qᵢ)⁻¹`. -/
abbrev BorelDoubleQuotient := RingQuot (BorelDoubleRel hq β hβl hβr)

local notation "mkQ" => RingQuot.mkAlgHom K (BorelDoubleRel hq β hβl hβr)
local notation "incA" => Double.includeA (φ := φ₀)
local notation "incB" => Double.includeB (φ := φ₀)

/-- The two copies `K_y ⊗ 1` and `1 ⊗ K_y` of the torus agree in the torus-amalgamated double. -/
theorem borelDoubleQuotient_mk_includeA_k (y : Y) :
    mkQ (incA ⟨k D q y, k_mem_positiveBorel D q y⟩) =
      mkQ (incB ⟨k D q y, k_mem_negativeBorel D q y⟩) :=
  RingQuot.mkAlgHom_rel K (.k y)

private theorem inv_sub_smul_sub_comm {M : Type*} [AddCommGroup M] [Module K M] (a b : K)
    (x y : M) : (a - b)⁻¹ • (x - y) = (b - a)⁻¹ • (y - x) := by
  rw [← neg_sub b a, ← neg_sub y x, inv_neg, neg_smul_neg]

/-- The commutator of `Eᵢ` and `Fⱼ` in the torus-amalgamated double is the one in `U`. -/
private theorem mk_e_mul_f_sub_f_mul_e (i j : ι) :
    mkQ (incA ⟨e D q i, e_mem_positiveBorel D q i⟩) *
          mkQ (incB ⟨f D q j, f_mem_negativeBorel D q j⟩) -
        mkQ (incB ⟨f D q j, f_mem_negativeBorel D q j⟩) *
          mkQ (incA ⟨e D q i, e_mem_positiveBorel D q i⟩) =
      if i = j then (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (mkQ (incA ⟨k D q (D.simpleTorus i), k_mem_positiveBorel D q _⟩) -
          mkQ (incA ⟨k D q (-D.simpleTorus i), k_mem_positiveBorel D q _⟩)) else 0 := by
  have h := congrArg mkQ (borelDouble_e_mul_f_sub_f_mul_e (hq := hq) (γ := γ₀) (β := β)
    (hβl := hβl) (hβr := hβr) i j)
  rw [map_sub, map_mul, map_mul] at h
  rw [h]
  split_ifs
  · rw [map_smul, map_sub, ← borelDoubleQuotient_mk_includeA_k]
    exact inv_sub_smul_sub_comm _ _ _ _
  · rw [map_zero]

/-- The generators `Eᵢ ⊗ 1`, `1 ⊗ Fᵢ` and `K_y ⊗ 1` of the torus-amalgamated double satisfy the
relations of `U`. -/
private def borelDoubleTuple : GeneratorTuple D q (BorelDoubleQuotient hq β hβl hβr) where
  e i := mkQ (incA ⟨e D q i, e_mem_positiveBorel D q i⟩)
  f i := mkQ (incB ⟨f D q i, f_mem_negativeBorel D q i⟩)
  k y := mkQ (incA ⟨k D q y, k_mem_positiveBorel D q y⟩)
  k_zero := by
    rw [show (⟨k D q 0, k_mem_positiveBorel D q 0⟩ : positiveBorel D q) = 1 from
      Subtype.ext (k_zero D q), map_one, map_one]
  k_mul_k y z := by
    simp only [← map_mul, MulMemClass.mk_mul_mk, k_mul_k]
  conjugate_e y i := by
    simp only [← map_mul, ← map_smul, MulMemClass.mk_mul_mk, k_mul_e_mul_k_neg,
      SetLike.mk_smul_mk]
  conjugate_f y i := by
    simp only [borelDoubleQuotient_mk_includeA_k, ← map_mul, ← map_smul, MulMemClass.mk_mul_mk,
      k_mul_f_mul_k_neg, SetLike.mk_smul_mk]
  commutator_self i := by simpa using mk_e_mul_f_sub_f_mul_e hq β hβl hβr i i
  commutator_ne := fun {i j} hij ↦ by simpa [hij] using mk_e_mul_f_sub_f_mul_e hq β hβl hβr i j
  radical_e x hx := by
    let u (i : ι) : positiveBorel D q := ⟨e D q i, e_mem_positiveBorel D q i⟩
    have h : FreeAlgebra.lift K (fun i ↦ mkQ (incA (u i))) =
        ((mkQ).comp incA).comp (FreeAlgebra.lift K u) :=
      FreeAlgebra.hom_ext (funext fun i ↦ by simp)
    have hv : (positiveBorel D q).val.comp (FreeAlgebra.lift K u) = FreeAlgebra.lift K (e D q) :=
      FreeAlgebra.hom_ext (funext fun i ↦ by simp [u])
    have h0 : FreeAlgebra.lift K u x = 0 :=
      Subtype.ext ((DFunLike.congr_fun hv x).trans
        (freeAlgebraLift_e_eq_zero_of_mem_halfRadical hx))
    exact (DFunLike.congr_fun h x).trans (by rw [AlgHom.comp_apply, h0, map_zero])
  radical_f x hx := by
    let u (i : ι) : negativeBorel D q := ⟨f D q i, f_mem_negativeBorel D q i⟩
    have h : FreeAlgebra.lift K (fun i ↦ mkQ (incB (u i))) =
        ((mkQ).comp incB).comp (FreeAlgebra.lift K u) :=
      FreeAlgebra.hom_ext (funext fun i ↦ by simp)
    have hv : (negativeBorel D q).val.comp (FreeAlgebra.lift K u) = FreeAlgebra.lift K (f D q) :=
      FreeAlgebra.hom_ext (funext fun i ↦ by simp [u])
    have h0 : FreeAlgebra.lift K u x = 0 :=
      Subtype.ext ((DFunLike.congr_fun hv x).trans
        (freeAlgebraLift_f_eq_zero_of_mem_halfRadical hx))
    exact (DFunLike.congr_fun h x).trans (by rw [AlgHom.comp_apply, h0, map_zero])

/-- The generator map `borelDoubleHom` on the quotient of the double: the map underlying
`borelDoubleQuotientEquiv`. -/
private def borelDoubleQuotientHom : BorelDoubleQuotient hq β hβl hβr →ₐ[K] U :=
  RingQuot.liftAlgHom K ⟨borelDoubleHom hq β hβl hβr, by rintro _ _ ⟨y⟩; simp⟩

private theorem borelDoubleQuotientHom_mk (x : Double φ₀) :
    borelDoubleQuotientHom hq β hβl hβr (mkQ x) = borelDoubleHom hq β hβl hβr x :=
  RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _

/-- **The quantized enveloping algebra is the torus-amalgamated double of its Borel
subalgebras**: `D_φ(B₊, B₋) / (K_y ⊗ 1 = 1 ⊗ K_y) ≃ U`, `a ⊗ b ↦ a b`. -/
def borelDoubleQuotientEquiv : BorelDoubleQuotient hq β hβl hβr ≃ₐ[K] U :=
  AlgEquiv.ofAlgHom (borelDoubleQuotientHom hq β hβl hβr) (lift (borelDoubleTuple hq β hβl hβr))
    (hom_ext (fun i ↦ by simp [borelDoubleTuple, borelDoubleQuotientHom_mk])
      (fun i ↦ by simp [borelDoubleTuple, borelDoubleQuotientHom_mk])
      (fun y ↦ by simp [borelDoubleTuple, borelDoubleQuotientHom_mk]))
    (RingQuot.ringQuot_ext' K _ _ (Double.algHom_ext
      (positiveBorel_algHom_ext D q
        (fun i ↦ by simp [borelDoubleTuple, borelDoubleQuotientHom_mk])
        (fun y ↦ by simp [borelDoubleTuple, borelDoubleQuotientHom_mk]))
      (negativeBorel_algHom_ext D q
        (fun i ↦ by simp [borelDoubleTuple, borelDoubleQuotientHom_mk])
        (fun y ↦ by simp [borelDoubleTuple, borelDoubleQuotientHom_mk,
          borelDoubleQuotient_mk_includeA_k]))))

/-- Composed with the quotient map, the isomorphism is the generator map `borelDoubleHom`. -/
@[simp]
theorem borelDoubleQuotientEquiv_mk (x : Double φ₀) :
    borelDoubleQuotientEquiv hq β hβl hβr (mkQ x) = borelDoubleHom hq β hβl hβr x :=
  borelDoubleQuotientHom_mk hq β hβl hβr x

/-- The isomorphism sends the class of `a ⊗ b` to `a b`. -/
theorem borelDoubleQuotientEquiv_mk_pure (a : positiveBorel D q) (b : negativeBorel D q) :
    borelDoubleQuotientEquiv hq β hβl hβr (mkQ (Double.pure a b)) = a * b := by
  rw [borelDoubleQuotientEquiv_mk, ← Double.includeA_mul_includeB, map_mul,
    borelDoubleHom_includeA, borelDoubleHom_includeB]

/-- The inverse isomorphism sends `Eᵢ` to the class of `Eᵢ ⊗ 1`. -/
@[simp]
theorem borelDoubleQuotientEquiv_symm_e (i : ι) :
    (borelDoubleQuotientEquiv hq β hβl hβr).symm (e D q i) =
      mkQ (incA ⟨e D q i, e_mem_positiveBorel D q i⟩) := by
  rw [AlgEquiv.symm_apply_eq, borelDoubleQuotientEquiv_mk, borelDoubleHom_includeA]

/-- The inverse isomorphism sends `Fᵢ` to the class of `1 ⊗ Fᵢ`. -/
@[simp]
theorem borelDoubleQuotientEquiv_symm_f (i : ι) :
    (borelDoubleQuotientEquiv hq β hβl hβr).symm (f D q i) =
      mkQ (incB ⟨f D q i, f_mem_negativeBorel D q i⟩) := by
  rw [AlgEquiv.symm_apply_eq, borelDoubleQuotientEquiv_mk, borelDoubleHom_includeB]

/-- The inverse isomorphism sends `K_y` to the class of `K_y ⊗ 1`, which is also that of
`1 ⊗ K_y` (`borelDoubleQuotient_mk_includeA_k`). -/
@[simp]
theorem borelDoubleQuotientEquiv_symm_k (y : Y) :
    (borelDoubleQuotientEquiv hq β hβl hβr).symm (k D q y) =
      mkQ (incA ⟨k D q y, k_mem_positiveBorel D q y⟩) := by
  rw [AlgEquiv.symm_apply_eq, borelDoubleQuotientEquiv_mk, borelDoubleHom_includeA]

end TauCeti.QuantizedEnvelopingAlgebra
