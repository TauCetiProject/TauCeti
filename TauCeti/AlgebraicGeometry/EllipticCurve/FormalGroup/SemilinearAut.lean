/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Twist.Cocycle
public import TauCeti.RingTheory.FormalGroup.SemilinearAut

/-!
# Automorphisms of a Weierstrass curve act on its formal group

An automorphism `α` of a Weierstrass curve `W` over a commutative ring `R`, a change of variables
with `α • W = W`, induces an automorphism `α̂` of the formal group `Ê_W` of `W`, the expansion of
the curve map in the formal parameter `z = -x/y` at the identity. The assignment `α ↦ α̂` is an
injective group homomorphism from `Aut(W)` to the formal coordinates fixing `Ê_W`: a change of
variables is detected by its formal parameter transition
(`WeierstrassCurve.VariableChange.formalCoordinate_eq_one_iff`).

For a curve `W` over a field `K` and an extension `L/K`, the Galois group `Gal(L/K)` acts on the
automorphisms of `W` over `L` through their coefficients, and the semidirect product
`Aut(W_L) ⋊ Gal(L/K)` is the group of `K`-semilinear automorphisms of `W_L`. Sending `(α, σ)` to
`(α̂, σ)` embeds it in the group `FormalGroup.semilinearAutGroup` of semilinear automorphisms of
the formal group of `W_L`: since `W` is defined over `K`, every `σ` fixes `Ê_{W_L}`. For the
supersingular curve `y² = x³ - x` over `𝔽₃` and `L = 𝔽₉` this is the embedding of the group of
order `24` into the extended Morava stabilizer group `𝔾(𝔽₉, Ê_C)` through which the group acts on
Morava `E`-theory.

## Main definitions

* `WeierstrassCurve.autGroupToFormalCoordinate`: the homomorphism `α ↦ α̂` from the automorphism
  group of `W` to the formal coordinates.
* `WeierstrassCurve.semilinearAutToFormalGroupSemilinearAutGroup`: the homomorphism
  `(α, σ) ↦ (α̂, σ)` from `Aut(W_L) ⋊ Gal(L/K)` (`WeierstrassCurve.SemilinearAut W L`) to the
  semilinear automorphisms of the formal group of `W_L`.

## Main results

* `WeierstrassCurve.autGroupToFormalCoordinate_injective` and
  `WeierstrassCurve.semilinearAutToFormalGroupSemilinearAutGroup_injective`: both homomorphisms
  are injective.
* `WeierstrassCurve.autGroupToFormalCoordinate_smul_formalGroup`: `α̂` fixes the formal group law
  of `W`.

## Implementation notes

The formal parameter transition `α.formalCoordinate W` of a change of variables `α` is the series
of the curve map from `α • W` to `W`. Mathlib's product of changes of variables satisfies
`(α * β) • W = α • β • W`, so it composes these curve maps in the opposite order, and
`α ↦ α.formalCoordinate W` reverses products on `Aut(W)`. We therefore let `α` act through the
inverse transition, the series of the curve map from `W` to `α • W = W`, which is a homomorphism.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, IV.1 and IV.2.
* P. G. Goerss, *Realizing families of Landweber exact homology theories*, §1.
-/

public section

noncomputable section

open TauCeti

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The automorphism `α̂` of the formal group of `W` induced by an automorphism `α` of `W`: the
formal series of the curve map from `W` to `α • W = W`, which is the inverse of the formal
parameter transition `α.formalCoordinate W` from `α • W` to `W`. -/
def autGroupToFormalCoordinate : W.autGroup →* FormalCoordinate R where
  toFun α := (α.val.formalCoordinate W)⁻¹
  map_one' := by simp
  map_mul' α β := by
    have hβ : β.val • W = W := β.property
    simp [VariableChange.formalCoordinate_mul, hβ]

theorem autGroupToFormalCoordinate_apply (α : W.autGroup) :
    W.autGroupToFormalCoordinate α = (α.val.formalCoordinate W)⁻¹ :=
  (rfl)

/-- The homomorphism `α ↦ α̂` from `Aut(W)` to the formal coordinates is injective: an
automorphism of `W` inducing the identity on the formal group is the identity. -/
theorem autGroupToFormalCoordinate_injective : Function.Injective W.autGroupToFormalCoordinate :=
  (injective_iff_map_eq_one _).mpr fun _ h ↦ Subtype.ext <|
    VariableChange.formalCoordinate_eq_one_iff.mp (inv_eq_one.mp h)

/-- The coordinate change `α̂` induced by an automorphism `α` of `W` fixes the formal group law of
`W`: it is an automorphism of the formal group. -/
@[simp]
theorem autGroupToFormalCoordinate_smul_formalGroup (α : W.autGroup) :
    W.autGroupToFormalCoordinate α • formalGroup W = formalGroup W := by
  have hα : α.val • W = W := α.property
  rw [autGroupToFormalCoordinate_apply, ← VariableChange.formalGroup_smul, hα]

end CommRing

section Galois

variable {K : Type*} [Field K] (W : WeierstrassCurve K) {L : Type*} [Field L] [Algebra K L]

/-- The coordinate change induced by an automorphism of `W` over `L` commutes with the Galois
action on coefficients. -/
theorem autGroupToFormalCoordinate_autCoeffEquiv_symm_smul (σ : Gal(L/K)) (α : W.AutCoeff L) :
    (W.baseChange L).autGroupToFormalCoordinate ((W.autCoeffEquiv L).symm (σ • α)) =
      FormalCoordinate.map (σ : L →+* L)
        ((W.baseChange L).autGroupToFormalCoordinate ((W.autCoeffEquiv L).symm α)) := by
  have hW : (W.baseChange L).map (σ : L →+* L) = W.baseChange L := by
    simpa only [AlgEquiv.toAlgHom_toRingHom] using W.map_baseChange (σ : L →ₐ[K] L)
  rw [autGroupToFormalCoordinate_apply, autGroupToFormalCoordinate_apply, map_inv,
    ← VariableChange.map_formalCoordinate, hW, autCoeffEquiv_symm_smul]

variable (L)

/-- **`K`-semilinear automorphisms of `W_L` act on its formal group.** The homomorphism
`(α, σ) ↦ (α̂, σ)` from `Aut(W_L) ⋊ Gal(L/K)` to the group of semilinear automorphisms of the
formal group `Ê_{W_L}`, where `α̂` is the automorphism of `Ê_{W_L}` induced by `α`
(`WeierstrassCurve.autGroupToFormalCoordinate`). It is the map of semidirect products given by
`α ↦ α̂` and `σ ↦ σ`, which lands in the stabilizer of `Ê_{W_L}`. -/
def semilinearAutToFormalGroupSemilinearAutGroup :
    W.SemilinearAut L →* (formalGroup (W.baseChange L)).semilinearAutGroup :=
  (SemidirectProduct.map
    ((W.baseChange L).autGroupToFormalCoordinate.comp (W.autCoeffEquiv L).symm.toMonoidHom)
    (MulSemiringAction.toRingAut Gal(L/K) L) fun σ ↦ MonoidHom.ext fun α ↦ by
      simp [autGroupToFormalCoordinate_autCoeffEquiv_symm_smul]).codRestrict _
    fun g ↦ FormalGroup.mem_semilinearAutGroup_iff.mpr <| by
      have hF : (formalGroup (W.baseChange L)).map (g.right : L →+* L) =
          formalGroup (W.baseChange L) := by
        simpa only [AlgEquiv.toAlgHom_toRingHom] using
          W.map_formalGroup_baseChange (g.right : L →ₐ[K] L)
      simp [hF]

@[simp]
theorem semilinearAutToFormalGroupSemilinearAutGroup_apply_left (g : W.SemilinearAut L) :
    (W.semilinearAutToFormalGroupSemilinearAutGroup L g).val.left =
      (W.baseChange L).autGroupToFormalCoordinate ((W.autCoeffEquiv L).symm g.left) :=
  (rfl)

@[simp]
theorem semilinearAutToFormalGroupSemilinearAutGroup_apply_right (g : W.SemilinearAut L) :
    (W.semilinearAutToFormalGroupSemilinearAutGroup L g).val.right =
      MulSemiringAction.toRingAut Gal(L/K) L g.right :=
  (rfl)

/-- **`Aut(W_L) ⋊ Gal(L/K)` embeds in the semilinear automorphisms of the formal group of `W_L`**:
an element `(α, σ)` acting trivially on `L` and on the formal group is the identity. -/
theorem semilinearAutToFormalGroupSemilinearAutGroup_injective :
    Function.Injective (W.semilinearAutToFormalGroupSemilinearAutGroup L) := by
  intro g h hgh
  refine SemidirectProduct.ext ((W.autCoeffEquiv L).symm.injective
    ((W.baseChange L).autGroupToFormalCoordinate_injective (congrArg (·.val.left) hgh)))
    (AlgEquiv.ext fun x ↦ ?_)
  simpa using congrArg (fun y ↦ (y.val.right : RingAut L) x) hgh

end Galois

end WeierstrassCurve
