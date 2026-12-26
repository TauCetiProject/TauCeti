/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.Double.Quotient
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ScalarExtension

/-!
# The Borel double over an extension of the field of parameters

The torus-amalgamated double `TauCeti.QuantizedEnvelopingAlgebra.BorelDoubleQuotient` of the Borel
subalgebras needs a toral bicharacter `β` on `Y` with
`β(dᵢhᵢ, y) = β(y, dᵢhᵢ) = q^(-⟨αᵢ, y⟩)`. A toral form `B` of scale `N` gives the bicharacter
`β(y, z) = t^(-B(y, z))` for a root `t` of `q` of order `N`
(`TauCeti.CartanDatum.ToralForm.bichar_inv_simpleTorus_left`), which the field `K` of the quantized
enveloping algebra `U_K` need not contain.

Let `L` be a field extension of `K` over which there is such a `β`, for instance `L = k(t)` over
`K = k(v)`, `v = tᴺ`. This file shows that the double over `L` is `L ⊗[K] U_K`, and that its
relations descend to `K`: the ring homomorphism from `U_K` to the double that sends `Eᵢ`, `Fᵢ`,
`K_y` to the classes of `Eᵢ ⊗ 1`, `1 ⊗ Fᵢ`, `K_y ⊗ 1` is injective, so a relation with
coefficients in `K` between these classes holds in the double exactly when it holds in `U_K`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.borelDoubleQuotientExtensionEquiv`: the isomorphism of
  `L`-algebras from the double over `L` to `L ⊗[K] U_K`.
* `TauCeti.QuantizedEnvelopingAlgebra.toBorelDoubleQuotient`: the ring homomorphism from `U_K` to
  the double over `L`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.borelDoubleQuotientExtensionEquiv_toBorelDoubleQuotient`:
  the isomorphism sends the image of `x ∈ U_K` in the double to `1 ⊗ x`.
* `TauCeti.QuantizedEnvelopingAlgebra.toBorelDoubleQuotient_injective`: the map from `U_K` to the
  double is injective.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

variable {ι X Y K L : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [Field L]
  {D : CartanDatum ι X Y}

/-! ### The double over the extension -/

namespace QuantizedEnvelopingAlgebra

open SkewHopfPairing

variable [DecidableEq ι] {q : K} {q' : L} (hq' : q' ≠ 0) (β : AddChar Y (AddChar Y L))
  (hβl : ∀ i y, β (D.simpleTorus i) y = q' ^ (-D.pairing (D.root i) y))
  (hβr : ∀ i y, β y (D.simpleTorus i) = q' ^ (-D.pairing (D.root i) y))

local notation "φ₀" => borelSkewHopfPairing hq'
  (fun i ↦ ((q' ^ D.symmetrizer i)⁻¹ - q' ^ D.symmetrizer i)⁻¹) β hβl hβr
local notation "mkQ" => RingQuot.mkAlgHom L (BorelDoubleRel hq' β hβl hβr)
local notation "incA" => Double.includeA (φ := φ₀)
local notation "incB" => Double.includeB (φ := φ₀)

/-- **The torus-amalgamated double over `L` is `L ⊗[K] U_K`**, for a field extension `L` of `K`
taking `q` to `q'` and a toral bicharacter `β` with values in `L`. -/
def borelDoubleQuotientExtensionEquiv [Algebra K L] (hq : algebraMap K L q = q') :
    BorelDoubleQuotient hq' β hβl hβr ≃ₐ[L] L ⊗[K] QuantizedEnvelopingAlgebra D q :=
  (borelDoubleQuotientEquiv hq' β hβl hβr).trans (scalarExtensionEquiv hq).symm

section Algebra

variable [Algebra K L] (hq : algebraMap K L q = q')

/-- The isomorphism is the isomorphism of the double with `U_L`, followed by that of `U_L` with
`L ⊗[K] U_K`. -/
theorem borelDoubleQuotientExtensionEquiv_apply (x : BorelDoubleQuotient hq' β hβl hβr) :
    borelDoubleQuotientExtensionEquiv hq' β hβl hβr hq x =
      (scalarExtensionEquiv hq).symm (borelDoubleQuotientEquiv hq' β hβl hβr x) :=
  (rfl)

/-- The isomorphism sends the class of `Eᵢ ⊗ 1` to `1 ⊗ Eᵢ`. -/
@[simp]
theorem borelDoubleQuotientExtensionEquiv_mk_includeA_e (i : ι) :
    borelDoubleQuotientExtensionEquiv hq' β hβl hβr hq
      (mkQ (incA ⟨e D q' i, e_mem_positiveBorel D q' i⟩)) = 1 ⊗ₜ e D q i := by
  simp [borelDoubleQuotientExtensionEquiv_apply]

/-- The isomorphism sends the class of `1 ⊗ Fᵢ` to `1 ⊗ Fᵢ`. -/
@[simp]
theorem borelDoubleQuotientExtensionEquiv_mk_includeB_f (i : ι) :
    borelDoubleQuotientExtensionEquiv hq' β hβl hβr hq
      (mkQ (incB ⟨f D q' i, f_mem_negativeBorel D q' i⟩)) = 1 ⊗ₜ f D q i := by
  simp [borelDoubleQuotientExtensionEquiv_apply]

/-- The isomorphism sends the class of `K_y ⊗ 1`, which is also that of `1 ⊗ K_y`
(`borelDoubleQuotient_mk_includeB_k`), to `1 ⊗ K_y`. -/
@[simp]
theorem borelDoubleQuotientExtensionEquiv_mk_includeA_k (y : Y) :
    borelDoubleQuotientExtensionEquiv hq' β hβl hβr hq
      (mkQ (incA ⟨k D q' y, k_mem_positiveBorel D q' y⟩)) = 1 ⊗ₜ k D q y := by
  simp [borelDoubleQuotientExtensionEquiv_apply]

end Algebra

/-! ### Descent of the relations -/

variable (σ : K →+* L) (hq : σ q = q')

/-- The ring homomorphism from `U_K` to the torus-amalgamated double over `L` that is `σ` on
scalars and sends `Eᵢ`, `Fᵢ`, `K_y` to the classes of `Eᵢ ⊗ 1`, `1 ⊗ Fᵢ`, `K_y ⊗ 1`. -/
def toBorelDoubleQuotient :
    QuantizedEnvelopingAlgebra D q →+* BorelDoubleQuotient hq' β hβl hβr :=
  ((borelDoubleQuotientEquiv hq' β hβl hβr).symm : _ →+* _).comp (mapRingHom σ hq)

theorem toBorelDoubleQuotient_apply (x : QuantizedEnvelopingAlgebra D q) :
    toBorelDoubleQuotient hq' β hβl hβr σ hq x =
      (borelDoubleQuotientEquiv hq' β hβl hβr).symm (mapRingHom σ hq x) := by
  simp [toBorelDoubleQuotient]

@[simp]
theorem toBorelDoubleQuotient_e (i : ι) :
    toBorelDoubleQuotient hq' β hβl hβr σ hq (e D q i) =
      mkQ (incA ⟨e D q' i, e_mem_positiveBorel D q' i⟩) := by
  simp [toBorelDoubleQuotient_apply]

@[simp]
theorem toBorelDoubleQuotient_f (i : ι) :
    toBorelDoubleQuotient hq' β hβl hβr σ hq (f D q i) =
      mkQ (incB ⟨f D q' i, f_mem_negativeBorel D q' i⟩) := by
  simp [toBorelDoubleQuotient_apply]

@[simp]
theorem toBorelDoubleQuotient_k (y : Y) :
    toBorelDoubleQuotient hq' β hβl hβr σ hq (k D q y) =
      mkQ (incA ⟨k D q' y, k_mem_positiveBorel D q' y⟩) := by
  simp [toBorelDoubleQuotient_apply]

@[simp]
theorem toBorelDoubleQuotient_smul (c : K) (x : QuantizedEnvelopingAlgebra D q) :
    toBorelDoubleQuotient hq' β hβl hβr σ hq (c • x) =
      σ c • toBorelDoubleQuotient hq' β hβl hβr σ hq x := by
  simp [toBorelDoubleQuotient_apply]

/-- **The quantized enveloping algebra over `K` is a `K`-form of the double over `L`**: the
isomorphism of the double with `L ⊗[K] U_K` sends the image of `x ∈ U_K` to `1 ⊗ x`. -/
@[simp]
theorem borelDoubleQuotientExtensionEquiv_toBorelDoubleQuotient [Algebra K L]
    (hq : algebraMap K L q = q') (x : QuantizedEnvelopingAlgebra D q) :
    borelDoubleQuotientExtensionEquiv hq' β hβl hβr hq
      (toBorelDoubleQuotient hq' β hβl hβr (algebraMap K L) hq x) = 1 ⊗ₜ x := by
  simp [toBorelDoubleQuotient_apply, borelDoubleQuotientExtensionEquiv_apply]

/-- The inverse of the isomorphism sends `c ⊗ x` to the multiple by `c` of the image of `x ∈ U_K` in
the double. -/
@[simp]
theorem borelDoubleQuotientExtensionEquiv_symm_tmul [Algebra K L] (hq : algebraMap K L q = q')
    (c : L) (x : QuantizedEnvelopingAlgebra D q) :
    (borelDoubleQuotientExtensionEquiv hq' β hβl hβr hq).symm (c ⊗ₜ x) =
      c • toBorelDoubleQuotient hq' β hβl hβr (algebraMap K L) hq x := by
  rw [AlgEquiv.symm_apply_eq, map_smul, borelDoubleQuotientExtensionEquiv_toBorelDoubleQuotient,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The relations of the double descend to `K`**: the homomorphism from `U_K` to the double over
`L` is injective, so a relation with coefficients in `K` between the classes of the generators holds
in the double exactly when it holds in `U_K`. -/
theorem toBorelDoubleQuotient_injective :
    Function.Injective (toBorelDoubleQuotient hq' β hβl hβr (D := D) σ hq) := by
  intro x y h
  rw [toBorelDoubleQuotient_apply, toBorelDoubleQuotient_apply] at h
  exact σ.quantizedEnvelopingAlgebraMapRingHom_injective hq
    ((borelDoubleQuotientEquiv hq' β hβl hβr).symm.injective h)

end QuantizedEnvelopingAlgebra

end TauCeti
