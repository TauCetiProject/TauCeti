/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum

/-!
# Conjugation of the Hilbert class field

Let `K` be a number field with Hilbert class field `H` inside `Kˢ`, and let `σ` be a ring
automorphism of `K`, acting covariantly on ideal classes by `σ [𝔞] = [σ 𝔞]`. The case of interest
is `σ ∈ Gal(K/F)` for a finite Galois extension `K/F`, but no base field `F` is needed.

* `σ` extends to a ring automorphism `τ` of `H` (`exists_ringEquiv_hilbertClassField_extends`).
  Indeed every ring automorphism of `Kˢ` preserving `K` preserves `H`
  (`apply_mem_hilbertClassField_iff`): it carries `H` onto an abelian extension of `K` that is
  unramified at every finite and infinite place, which lies in `H` by maximality. For `K/F`
  Galois this says that `H` is Galois over `F`.
* The Artin isomorphism `Cl(𝓞 K) ≃* Gal(H/K)` is equivariant
  (`hilbertClassArtinEquiv_conj`): for every lift `τ` of `σ` and every class `c`,
  `Art(σ c) = τ ∘ Art(c) ∘ τ⁻¹`, the conjugation `RingEquiv.algAutCongr σ τ`. The right side does
  not depend on the lift, since two lifts differ by an element of the abelian group `Gal(H/K)`.
  On the class of a prime `𝔭` both sides are arithmetic Frobenius elements at the prime `τ 𝔓`
  above `σ 𝔭`, for any prime `𝔓` of `H` above `𝔭` (`RingEquiv.isArithFrobAt_algAutCongr`); these
  agree because `H/K` is unramified, and the classes of primes generate the class group.

For `K/F` Galois, the two results together say that `Gal(K/F)` acts on the abelian group
`Gal(H/K)` by conjugation through lifts, and that the Artin isomorphism is equivariant for this
action and the action on ideal classes.

## Main results

* `TauCeti.ClassFieldTheory.apply_mem_hilbertClassField_iff`: a ring automorphism of `Kˢ`
  restricting to an automorphism of `K` preserves the Hilbert class field.
* `TauCeti.ClassFieldTheory.exists_ringEquiv_hilbertClassField_extends`: every ring automorphism
  of `K` extends to the Hilbert class field.
* `TauCeti.ClassFieldTheory.hilbertClassArtinEquiv_conj`: the Artin isomorphism carries the
  action of `σ` on classes to conjugation by any lift of `σ`.

## References

* R. Sharifi, *Iwasawa Theory*, lecture notes, Propositions 1.3.1 and 1.3.2.
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- A ring automorphism `ρ` of `Kˢ` restricting to a ring automorphism `σ` of `K` maps the Hilbert
class field into itself: the image is an abelian extension of `K`, unramified at every finite and
infinite place because `ρ` transports these properties along `σ`, so it lies in the Hilbert class
field by maximality. -/
private theorem apply_mem_hilbertClassField_of_mem (ρ : SeparableClosure K ≃+* SeparableClosure K)
    (σ : K ≃+* K)
    (hρ : ∀ x : K,
      ρ (algebraMap K (SeparableClosure K) x) = algebraMap K (SeparableClosure K) (σ x))
    {x : SeparableClosure K} (hx : x ∈ hilbertClassField K) : ρ x ∈ hilbertClassField K := by
  let H := hilbertClassField K
  -- The image of `H` under `ρ`, an intermediate field over `K` because `σ` is onto.
  let M : IntermediateField K (SeparableClosure K) :=
    { H.toSubfield.map (ρ : SeparableClosure K →+* SeparableClosure K) with
      algebraMap_mem' := fun c ↦
        ⟨algebraMap K _ (σ.symm c), H.algebraMap_mem _, by
          rw [RingHom.coe_coe, hρ, RingEquiv.apply_symm_apply]⟩ }
  have hmem (y : H) : ρ y ∈ M := ⟨y, y.property, rfl⟩
  let g : H ≃+* M := RingEquiv.ofBijective
    (((ρ : SeparableClosure K →+* SeparableClosure K).comp (H.val : H →+* _)).codRestrict
      M.toSubfield hmem)
    ⟨RingHom.injective _, by rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩⟩
  have hcomp : (algebraMap K M).comp (σ : K →+* K) = (g : H →+* M).comp (algebraMap K H) :=
    RingHom.ext fun c ↦ Subtype.ext (hρ c).symm
  have : NumberField M := .of_ringEquiv _ _ g
  have : IsAbelianGalois K M := IsAbelianGalois.of_equiv_equiv σ g hcomp
  have hle := (fieldRange_le_hilbertClassField_iff M.val).2
    ⟨(RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff σ g hcomp).1
        (isUnramifiedAt_hilbertClassField K),
      IsUnramifiedAtInfinitePlaces.of_equiv_equiv σ g hcomp⟩
  exact hle ⟨⟨ρ x, hmem ⟨x, hx⟩⟩, rfl⟩

/-- **The Hilbert class field is stable under automorphisms of `Kˢ` preserving `K`.** If a ring
automorphism `ρ` of `Kˢ` restricts on `K` to a ring automorphism `σ` of `K`, then `ρ` maps the
Hilbert class field of `K` onto itself. -/
theorem apply_mem_hilbertClassField_iff (ρ : SeparableClosure K ≃+* SeparableClosure K)
    (σ : K ≃+* K)
    (hρ : ∀ x : K,
      ρ (algebraMap K (SeparableClosure K) x) = algebraMap K (SeparableClosure K) (σ x))
    {x : SeparableClosure K} : ρ x ∈ hilbertClassField K ↔ x ∈ hilbertClassField K := by
  refine ⟨fun hx ↦ ?_, apply_mem_hilbertClassField_of_mem ρ σ hρ⟩
  have hρ' (y : K) : ρ.symm (algebraMap K (SeparableClosure K) y) =
      algebraMap K (SeparableClosure K) (σ.symm y) :=
    ρ.symm_apply_eq.2 (by rw [hρ, RingEquiv.apply_symm_apply])
  simpa using apply_mem_hilbertClassField_of_mem ρ.symm σ.symm hρ' hx

/-- **Automorphisms extend to the Hilbert class field** (Sharifi, Proposition 1.3.1). Every ring
automorphism `σ` of a number field `K` extends to a ring automorphism `τ` of the Hilbert class
field of `K`. For `σ ∈ Gal(K/F)` with `K/F` finite Galois, this is the extension property behind
the Hilbert class field of `K` being Galois over `F`. The extension is unique only up to
`Gal(hilbertClassField K / K)`. -/
theorem exists_ringEquiv_hilbertClassField_extends (σ : K ≃+* K) :
    ∃ τ : hilbertClassField K ≃+* hilbertClassField K,
      ∀ x : K, τ (algebraMap K (hilbertClassField K) x) =
        algebraMap K (hilbertClassField K) (σ x) := by
  -- Extend `σ` to `Kˢ`, an algebraic closure of `K` since `K` is perfect, and restrict.
  let ρ := IsAlgClosure.equivOfEquiv (SeparableClosure K) (SeparableClosure K) σ
  have hρ (x : K) := IsAlgClosure.equivOfEquiv_algebraMap (SeparableClosure K)
    (SeparableClosure K) σ x
  refine ⟨
    { toFun y := ⟨ρ y, (apply_mem_hilbertClassField_iff ρ σ hρ).2 y.property⟩
      invFun y := ⟨ρ.symm y, (apply_mem_hilbertClassField_iff ρ σ hρ).1 <| by
        rw [RingEquiv.apply_symm_apply]; exact y.property⟩
      left_inv y := Subtype.ext (ρ.symm_apply_apply (y : SeparableClosure K))
      right_inv y := Subtype.ext (ρ.apply_symm_apply (y : SeparableClosure K))
      map_mul' y z := Subtype.ext (map_mul ρ (y : SeparableClosure K) z)
      map_add' y z := Subtype.ext (map_add ρ (y : SeparableClosure K) z) },
    fun x ↦ Subtype.ext (hρ x)⟩

variable {σ : K ≃+* K} {τ : hilbertClassField K ≃+* hilbertClassField K}

/-- Equivariance of the Artin isomorphism on the class of a prime `v`: both sides are arithmetic
Frobenius elements at the image under `τ` of any prime of the Hilbert class field above `v`. -/
private theorem hilbertClassArtinEquiv_conj_classGroupMk
    (hτ : ∀ x : K,
      τ (algebraMap K (hilbertClassField K) x) = algebraMap K (hilbertClassField K) (σ x))
    (v : HeightOneSpectrum (𝓞 K)) :
    hilbertClassArtinEquiv K (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) v.classGroupMk) =
      RingEquiv.algAutCongr σ τ hτ (hilbertClassArtinEquiv K v.classGroupMk) := by
  have := v.isMaximal
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (hilbertClassField K))))
  -- The prime `τ Q` lies over `σ v`, and `Hilbert / K` is unramified there.
  let Q' := Q.comap (RingOfIntegers.mapRingEquiv τ).symm
  have hQ' : Q'.LiesOver (v.asIdeal.map (RingOfIntegers.mapRingEquiv σ)) :=
    ⟨by rw [RingEquiv.under_comap_mapRingEquiv_symm σ τ hτ, ← Ideal.over_def Q v.asIdeal]⟩
  have hσv : v.asIdeal.map (RingOfIntegers.mapRingEquiv σ) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (RingEquiv.injective _)).not.2 v.ne_bot
  have : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
    isUnramifiedAt_hilbertClassField K
      ⟨Q', inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot hσv Q'⟩
  rw [v.classGroupMk_eq_mk0, ClassGroup.mulEquiv_mk0]
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    (isArithFrobAt_hilbertClassArtinEquiv_mk0 _ Q')
    (RingEquiv.isArithFrobAt_algAutCongr σ τ hτ (isArithFrobAt_hilbertClassArtinEquiv_mk0 _ Q))

/-- **Equivariance of the Artin isomorphism of the Hilbert class field** (Sharifi,
Proposition 1.3.2). Let `σ` be a ring automorphism of `K`, acting on ideal classes by
`σ [𝔞] = [σ 𝔞]`, and `τ` any ring automorphism of the Hilbert class field restricting to `σ`
(one exists by `exists_ringEquiv_hilbertClassField_extends`). Then the Artin symbol of `σ c` is
the conjugate `τ ∘ Art(c) ∘ τ⁻¹` of the Artin symbol of `c`, whose underlying ring automorphism is
`τ.symm.trans (Art(c).trans τ)` (`RingEquiv.toRingEquiv_algAutCongr`). -/
theorem hilbertClassArtinEquiv_conj
    (hτ : ∀ x : K,
      τ (algebraMap K (hilbertClassField K) x) = algebraMap K (hilbertClassField K) (σ x))
    (c : ClassGroup (𝓞 K)) :
    hilbertClassArtinEquiv K (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ) c) =
      RingEquiv.algAutCongr σ τ hτ (hilbertClassArtinEquiv K c) := by
  -- Both sides are homomorphisms in `c`, and the classes of primes generate the class group.
  obtain ⟨T, -, hT⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 K)
  have h := MonoidHom.eq_of_eqOn_dense hT
    (f := (hilbertClassArtinEquiv K).toMonoidHom.comp
      (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ)).toMonoidHom)
    (g := (RingEquiv.algAutCongr σ τ hτ).toMonoidHom.comp (hilbertClassArtinEquiv K).toMonoidHom)
    (by rintro _ ⟨v, -, rfl⟩; exact hilbertClassArtinEquiv_conj_classGroupMk hτ v)
  exact DFunLike.congr_fun h c

end TauCeti.ClassFieldTheory
