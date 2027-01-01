/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.PeriodicSystem
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Datum
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Polarizations of periodic systems of modules

Let `𝓛` be the set of lattices of a PEL datum over `O`, and let `Λ ↦ M_Λ` be a periodic system of
modules over an `O`-algebra `R`, for the underlying EL datum. A *polarization* with values in an
`R`-module `L` is a family of isomorphisms `M_Λ ≃ Hom_R(M_{Λ*}, L)`, that is of bilinear maps
`M_Λ × M_{Λ*} → L`, which are antisymmetric and compatible with the structure of the system: the
adjoint of the action of `a ∈ O_B` is the action of `a*`, and the adjoint of the map
`M_Λ → M_{Λ'}` lying over `b`, for `b Λ ⊆ Λ'`, is the map `M_{Λ'*} → M_{Λ*}` lying over `b*`.
Taking `b = 1` gives the compatibility with the transition maps, and `Λ' = b Λ` the one with the
periodicity isomorphisms.

Antisymmetry compares the pairing of `M_Λ` and `M_{Λ*}` with that of `M_{Λ*}` and `M_{Λ**}`. It is
stated through the transition map `M_Λ → M_{Λ**}`, so no module is transported along the equality
`Λ** = Λ`, and the definition makes sense without it. No condition beyond antisymmetry is
imposed when `2` is not invertible in `R`.

## Main definitions

* `TauCeti.PELDatum.Polarization D P L`: polarizations of the periodic system `P` with values in
  `L`.
* `TauCeti.PELDatum.Polarization.duality`: the isomorphisms `M_Λ ≃ Hom_R(M_{Λ*}, L)`.
* `TauCeti.PELDatum.Polarization.flipDuality`: the isomorphisms `M_{Λ*} ≃ Hom_R(M_Λ, L)`.
* `TauCeti.PELDatum.Polarization.ofTransition`: a polarization from pairings compatible with the
  transition maps and the periodicity isomorphisms.
* `TauCeti.PELDatum.Polarization.congrLine`, `TauCeti.PELDatum.Polarization.congr`: transport along
  an isomorphism of the modules of values, and along an isomorphism of periodic systems.
* `TauCeti.PELDatum.Polarization.baseChange`: extension of scalars, for finite projective `M_Λ`.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Chapter 3.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Definition 21.6.2.
-/

public section

open TensorProduct

universe u v w w' w'' x x'

namespace TauCeti.PELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V]

/-- A *polarization* with values in an `R`-module `L` of a periodic system `Λ ↦ M_Λ` over `R`, for a
PEL datum: bilinear maps `M_Λ × M_{Λ*} → L` which identify `M_Λ` with the module of linear maps
`M_{Λ*} → L`, for which the involution gives the adjoint of the action of `O_B` and of the maps
lying over the elements `b` normalizing `O_B`, and which are antisymmetric: exchanging the arguments
changes the sign, when `M_Λ` is mapped to `M_{Λ**}` by the transition map.

In the applications `L` is an invertible module. -/
structure Polarization (D : PELDatum O K B V) {R : Type u} [CommRing R] [Algebra O R]
    (P : ELDatum.PeriodicSystem.{u, w} D.toELDatum R) (L : Type x) [AddCommGroup L]
    [Module R L] where
  /-- The bilinear map `M_Λ × M_{Λ*} → L`. -/
  pairing : ∀ Λ, P.obj Λ →ₗ[R] P.obj (D.dual Λ) →ₗ[R] L
  /-- The bilinear map identifies `M_Λ` with the linear maps `M_{Λ*} → L`. -/
  bijective_pairing : ∀ Λ, Function.Bijective (pairing Λ)
  /-- The adjoint of the action of `a ∈ O_B` is the action of `a*`. -/
  pairing_action : ∀ Λ (a : D.order) (m : P.obj Λ) (n : P.obj (D.dual Λ)),
    pairing Λ (P.action Λ a m) n = pairing Λ m (P.action (D.dual Λ) (star a) n)
  /-- The adjoint of the map lying over `b` is the map lying over `b*`. -/
  pairing_map : ∀ (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ') (m : P.obj Λ)
    (n : P.obj (D.dual Λ')),
    pairing Λ' (P.map b h m) n = pairing Λ m (P.map (star b) (D.star_smul_dual_le h) n)
  /-- The pairings are antisymmetric. -/
  pairing_dual_transition_eq_neg : ∀ Λ (m : P.obj Λ) (n : P.obj (D.dual Λ)),
    pairing (D.dual Λ) n (P.transition (D.le_dual_dual Λ) m) = -pairing Λ m n

namespace Polarization

attribute [simp] pairing_dual_transition_eq_neg

variable {D : PELDatum O K B V} {R : Type u} [CommRing R] [Algebra O R]
  {P : ELDatum.PeriodicSystem.{u, w} D.toELDatum R}
  {Q : ELDatum.PeriodicSystem.{u, w'} D.toELDatum R}
  {L : Type x} [AddCommGroup L] [Module R L] {L' : Type x'} [AddCommGroup L'] [Module R L']

/-- A polarization is determined by its bilinear maps. -/
@[ext]
theorem ext {ψ ψ' : D.Polarization P L} (h : ∀ Λ, ψ.pairing Λ = ψ'.pairing Λ) : ψ = ψ' := by
  cases ψ
  cases ψ'
  congr
  exact funext h

section Basic

variable (ψ : D.Polarization P L)

/-- The isomorphism of `M_Λ` with the module of linear maps `M_{Λ*} → L` given by a polarization. -/
noncomputable def duality (Λ : D.Lattice) : P.obj Λ ≃ₗ[R] P.obj (D.dual Λ) →ₗ[R] L :=
  .ofBijective (ψ.pairing Λ) (ψ.bijective_pairing Λ)

@[simp]
theorem duality_apply (Λ : D.Lattice) (m : P.obj Λ) : ψ.duality Λ m = ψ.pairing Λ m :=
  (rfl)

/-- The inverse of the duality isomorphism sends a linear map `f : M_{Λ*} → L` to the element of
`M_Λ` whose pairing with `M_{Λ*}` is `f`. -/
@[simp]
theorem pairing_duality_symm (Λ : D.Lattice) (f : P.obj (D.dual Λ) →ₗ[R] L) :
    ψ.pairing Λ ((ψ.duality Λ).symm f) = f := by
  rw [← duality_apply, LinearEquiv.apply_symm_apply]

@[simp]
theorem duality_symm_pairing (Λ : D.Lattice) (m : P.obj Λ) :
    (ψ.duality Λ).symm (ψ.pairing Λ m) = m := by
  rw [← duality_apply, LinearEquiv.symm_apply_apply]

/-- Two elements of `M_Λ` with the same pairings with `M_{Λ*}` are equal. -/
theorem pairing_ext {Λ : D.Lattice} {m m' : P.obj Λ}
    (h : ∀ n, ψ.pairing Λ m n = ψ.pairing Λ m' n) : m = m' :=
  (ψ.bijective_pairing Λ).1 (LinearMap.ext h)

/-- The transition maps `M_Λ → M_{Λ'}` and `M_{Λ'*} → M_{Λ*}` are adjoint. -/
theorem pairing_transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ)
    (n : P.obj (D.dual Λ')) :
    ψ.pairing Λ' (P.transition h m) n = ψ.pairing Λ m (P.transition (D.dual_antitone h) n) := by
  simp only [P.transition_apply, ψ.pairing_map, star_one]

/-- The pairing `M_Λ × M_{Λ*} → L` also identifies `M_{Λ*}` with the module of linear maps
`M_Λ → L`, whether or not `Λ** = Λ`. -/
theorem bijective_flip_pairing (Λ : D.Lattice) : Function.Bijective (ψ.pairing Λ).flip := by
  -- The lattices `Λ***` and `Λ*` are equal. So the pairings of `Λ` and `Λ**` have the same second
  -- argument, and as both are bijective, the transition map `M_Λ → M_{Λ**}` is bijective.
  let s : P.obj (D.dual (D.dual (D.dual Λ))) ≃ₗ[R] P.obj (D.dual Λ) :=
    .ofBijective (P.transition (D.dual_antitone (D.le_dual_dual Λ))).toLinearMap
      (P.bijective_transition _ (D.le_dual_dual _))
  have ht : Function.Bijective (P.transition (D.le_dual_dual Λ)).toLinearMap := by
    have h : ψ.pairing (D.dual (D.dual Λ)) ∘ₗ (P.transition (D.le_dual_dual Λ)).toLinearMap =
        (s.symm.arrowCongr (.refl R L)).toLinearMap ∘ₗ ψ.pairing Λ := by
      ext m n
      simp [s, ψ.pairing_transition]
    rw [← (ψ.bijective_pairing _).of_comp_iff', ← LinearMap.coe_comp, h, LinearMap.coe_comp]
    exact (LinearEquiv.bijective _).comp (ψ.bijective_pairing Λ)
  -- By antisymmetry the flipped pairing is that of `Λ*`, up to this transition map and the sign.
  have h : (ψ.pairing Λ).flip = ((LinearEquiv.ofBijective _ ht).symm.arrowCongr
      (.neg R)).toLinearMap ∘ₗ ψ.pairing (D.dual Λ) := by
    ext n m
    simp
  rw [h, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp (ψ.bijective_pairing _)

/-- The isomorphism of `M_{Λ*}` with the module of linear maps `M_Λ → L` given by a polarization. -/
noncomputable def flipDuality (Λ : D.Lattice) : P.obj (D.dual Λ) ≃ₗ[R] P.obj Λ →ₗ[R] L :=
  .ofBijective (ψ.pairing Λ).flip (ψ.bijective_flip_pairing Λ)

@[simp]
theorem flipDuality_apply (Λ : D.Lattice) (n : P.obj (D.dual Λ)) :
    ψ.flipDuality Λ n = (ψ.pairing Λ).flip n :=
  (rfl)

/-- The inverse of `flipDuality` sends a linear map `f : M_Λ → L` to the element of `M_{Λ*}` whose
pairing with `M_Λ` is `f`. -/
@[simp]
theorem pairing_flipDuality_symm (Λ : D.Lattice) (f : P.obj Λ →ₗ[R] L) (m : P.obj Λ) :
    ψ.pairing Λ m ((ψ.flipDuality Λ).symm f) = f m := by
  rw [← LinearMap.flip_apply, ← flipDuality_apply, LinearEquiv.apply_symm_apply]

@[simp]
theorem flipDuality_symm_flip_pairing (Λ : D.Lattice) (n : P.obj (D.dual Λ)) :
    (ψ.flipDuality Λ).symm ((ψ.pairing Λ).flip n) = n := by
  rw [← flipDuality_apply, LinearEquiv.symm_apply_apply]

/-- The adjoint of the periodicity isomorphism `θ_b : M_Λ → M_{bΛ}` is the map lying over `b*` from
the module of `(b Λ)* = (b*)⁻¹ Λ*` to that of `Λ*`. -/
theorem pairing_periodicity (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ)
    (n : P.obj (D.dual (b • Λ))) :
    ψ.pairing (b • Λ) (P.periodicity b Λ m) n =
      ψ.pairing Λ m (P.map (star b) (D.star_smul_dual_le le_rfl) n) := by
  rw [P.periodicity_apply, ψ.pairing_map]

/-- The pairings are invariant under the maps lying over `b` and `(b*)⁻¹`. -/
@[simp]
theorem pairing_map_map_inv_star (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    (h' : (star b)⁻¹ • D.dual Λ ≤ D.dual Λ') (m : P.obj Λ) (n : P.obj (D.dual Λ)) :
    ψ.pairing Λ' (P.map b h m) (P.map (star b)⁻¹ h' n) = ψ.pairing Λ m n := by
  rw [ψ.pairing_map, P.map_map _ _ _ _ (by simp)]
  simp only [mul_inv_cancel, P.map_one]

end Basic

/-- A polarization constructed from pairings `M_Λ × M_{Λ*} → L` which are compatible with the
transition maps and with the periodicity isomorphisms. -/
@[expose, simps]
def ofTransition (pairing : ∀ Λ, P.obj Λ →ₗ[R] P.obj (D.dual Λ) →ₗ[R] L)
    (bijective_pairing : ∀ Λ, Function.Bijective (pairing Λ))
    (pairing_action : ∀ Λ (a : D.order) (m : P.obj Λ) (n : P.obj (D.dual Λ)),
      pairing Λ (P.action Λ a m) n = pairing Λ m (P.action (D.dual Λ) (star a) n))
    (pairing_transition : ∀ {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (m : P.obj Λ) (n : P.obj (D.dual Λ')),
      pairing Λ' (P.transition h m) n = pairing Λ m (P.transition (D.dual_antitone h) n))
    (pairing_periodicity : ∀ (b : D.normalizer) (Λ : D.Lattice) (m : P.obj Λ)
      (n : P.obj (D.dual (b • Λ))),
      pairing (b • Λ) (P.periodicity b Λ m) n =
        pairing Λ m (P.map (star b) (D.star_smul_dual_le le_rfl) n))
    (pairing_dual_transition_eq_neg : ∀ Λ (m : P.obj Λ) (n : P.obj (D.dual Λ)),
      pairing (D.dual Λ) n (P.transition (D.le_dual_dual Λ) m) = -pairing Λ m n) :
    D.Polarization P L where
  pairing := pairing
  bijective_pairing := bijective_pairing
  pairing_action := pairing_action
  pairing_map b Λ Λ' h m n := by
    rw [P.map_eq_transition_periodicity, pairing_transition, pairing_periodicity,
      P.transition_apply, P.map_map _ _ _ _ (by simpa using D.star_smul_dual_le h)]
    simp only [mul_one]
  pairing_dual_transition_eq_neg := pairing_dual_transition_eq_neg

/-- Composing the pairings of a polarization with an isomorphism `L ≃ L'` gives a polarization with
values in `L'`. For `L = L'` this rescales the polarization. -/
@[expose, simps]
def congrLine (ψ : D.Polarization P L) (e : L ≃ₗ[R] L') : D.Polarization P L' where
  pairing Λ := (ψ.pairing Λ).compr₂ e
  -- The underlying function of `(ψ.pairing Λ).compr₂ e` is this composite by definition.
  bijective_pairing Λ :=
    (LinearEquiv.congrRight (M := P.obj (D.dual Λ)) e).bijective.comp (ψ.bijective_pairing Λ)
  pairing_action Λ a m n := by simp [ψ.pairing_action]
  pairing_map b Λ Λ' h m n := by simp [ψ.pairing_map]
  pairing_dual_transition_eq_neg Λ m n := by simp [ψ.pairing_dual_transition_eq_neg]

/-- Transport of a polarization along an isomorphism of periodic systems. -/
@[expose, simps]
def congr (ψ : D.Polarization P L) (e : P.Iso Q) : D.Polarization Q L where
  pairing Λ := (ψ.pairing Λ).compl₁₂ (e.symm.equiv Λ).toLinearMap
    (e.symm.equiv (D.dual Λ)).toLinearMap
  -- The underlying function of the pairing is this composite by definition of `compl₁₂`.
  bijective_pairing Λ :=
    ((e.equiv (D.dual Λ)).toLinearEquiv.arrowCongr (.refl R L)).bijective.comp <|
      (ψ.bijective_pairing Λ).comp (e.symm.equiv Λ).bijective
  pairing_action Λ a m n := by
    simp [ψ.pairing_action, -ELDatum.PeriodicSystem.Iso.symm_equiv]
  pairing_map b Λ Λ' h m n := by
    simp [ψ.pairing_map, -ELDatum.PeriodicSystem.Iso.symm_equiv]
  pairing_dual_transition_eq_neg Λ m n := by
    simp [ψ.pairing_dual_transition_eq_neg, -ELDatum.PeriodicSystem.Iso.symm_equiv]

section BaseChange

variable [∀ Λ, Module.Finite R (P.obj Λ)] [∀ Λ, Module.Projective R (P.obj Λ)]

/-- The extension of scalars of a polarization, with values in `S ⊗ L`. The modules of the system
are assumed to be finite projective, so that the formation of the linear maps `M_{Λ*} → L` commutes
with the extension of scalars. -/
@[expose, simps -isSimp]
noncomputable def baseChange (ψ : D.Polarization P L) (S : Type v) [CommRing S] [Algebra O S]
    [Algebra R S] [IsScalarTower O R S] : D.Polarization (P.baseChange S) (S ⊗[R] L) where
  pairing Λ := (ψ.pairing Λ).baseChange₂ S
  bijective_pairing Λ := LinearMap.bijective_baseChange₂ S (ψ.bijective_pairing Λ)
  pairing_action Λ a := by
    simp only [ELDatum.PeriodicSystem.baseChange_action]
    exact LinearMap.baseChange₂_baseChange_adjoint S (ψ.pairing_action Λ a)
  pairing_map b _ _ h := by
    simp only [ELDatum.PeriodicSystem.baseChange_map]
    exact LinearMap.baseChange₂_baseChange_adjoint S (ψ.pairing_map b h)
  pairing_dual_transition_eq_neg Λ m n := by
    -- The transition map is adjoint to the identity, for the swapped pairing and `-ψ.pairing Λ`.
    have h (x : S ⊗[R] P.obj Λ) (y : S ⊗[R] P.obj (D.dual Λ)) :
        (ψ.pairing (D.dual Λ)).baseChange₂ S y
          ((P.transition (D.le_dual_dual Λ)).toLinearMap.baseChange S x) =
            -(ψ.pairing Λ).baseChange₂ S x y := by
      have := LinearMap.baseChange₂_baseChange_adjoint S (p := (ψ.pairing (D.dual Λ)).flip)
        (q := -ψ.pairing Λ) (f := (P.transition (D.le_dual_dual Λ)).toLinearMap) (g := .id)
        (fun m n ↦ by simp) x y
      simpa [← LinearMap.flip_baseChange₂] using this
    -- The modules of `P.baseChange S` are `S ⊗[R] P.obj Λ` by definition (`baseChange_obj`), so the
    -- equations are composed and not rewritten.
    exact (congrArg _ (LinearMap.congr_fun
      (P.toLinearMap_baseChange_transition S (D.le_dual_dual Λ)) m)).trans (h m n)

/-- The extension of scalars of a polarization on pure tensors. -/
@[simp]
theorem baseChange_pairing_tmul_tmul (ψ : D.Polarization P L) (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] (Λ : D.Lattice) (a b : S) (m : P.obj Λ)
    (n : P.obj (D.dual Λ)) :
    (ψ.baseChange S).pairing Λ (a ⊗ₜ[R] m) (b ⊗ₜ[R] n) = (a * b) ⊗ₜ[R] ψ.pairing Λ m n :=
  -- The tensors lie in the modules of `P.baseChange S` by definition (`baseChange_obj`).
  LinearMap.baseChange₂_tmul_tmul ..

/-- The extension of scalars of a polarization on the vectors `1 ⊗ m`. -/
@[simp]
theorem baseChange_pairing_toBaseChange (ψ : D.Polarization P L) (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] (Λ : D.Lattice) (m : P.obj Λ)
    (n : P.obj (D.dual Λ)) :
    (ψ.baseChange S).pairing Λ (P.toBaseChange S Λ m) (P.toBaseChange S (D.dual Λ) n) =
      1 ⊗ₜ[R] ψ.pairing Λ m n := by
  rw [ELDatum.PeriodicSystem.toBaseChange_apply, ELDatum.PeriodicSystem.toBaseChange_apply,
    baseChange_pairing_tmul_tmul, mul_one]

end BaseChange

end Polarization

end TauCeti.PELDatum
