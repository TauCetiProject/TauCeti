/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.LinearAlgebra.RootSystem.Pi
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Automorphisms and duality of orthogonal sums of root pairings

Equivalences `P k ≃ Q k` of the factors give an equivalence of the orthogonal sums of root pairings.
In particular the product of the groups `Aut (P k)` acts on the orthogonal sum. If a group acts on
every `P k`, for example a Galois group on the root data of several reductive groups, then it acts
on the orthogonal sum, which is the root datum of the product of these groups.

All this is compatible with duality. The flip of an orthogonal sum is the orthogonal sum of the
flips (`RootPairing.flip_pi`), and the dual of the action on an orthogonal sum acts on the coweights
of every factor by the dual action. This is the statement on root data behind the fact that the dual
group of a product is the product of the dual groups, with the Galois group acting on every factor.

## Main definitions

* `RootPairing.Equiv.pi`: the equivalence of orthogonal sums given by equivalences of the factors.
* `RootPairing.Equiv.piAut`: the homomorphism from the product of the automorphism groups of the
  factors to the automorphism group of the orthogonal sum.
* `RootPairing.Base.piBasedAut`: the action of the based automorphisms of the factors on the
  orthogonal sum.

## Main results

* `RootPairing.Equiv.autFlip_piAut_smul`: `autFlip` acts factor by factor.
* `RootPairing.weylGroup_pi`: the Weyl group of an orthogonal sum is the product of the Weyl groups
  of the factors.
* `RootPairing.Base.piAut_mem_basedAut_iff`: an automorphism given by automorphisms of the factors
  preserves the base of the sum exactly when each of them preserves the base of its factor.
* `RootPairing.dualGaloisAction_piAut_comp_pi_smul`: the dual of the action on an orthogonal sum.

## References

* A. Borel, *Automorphic L-functions*, §2.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 (the Weyl group of an
  orthogonal sum).
* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §6.
-/

public section

open Function

namespace RootPairing

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] [NeZero (2 : R)]
  {ι M N : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
  [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)] {P : ∀ k, RootPairing (ι k) R (M k) (N k)}

namespace Equiv

section

variable {ι' M' N' : κ → Type*} [∀ k, AddCommGroup (M' k)] [∀ k, Module R (M' k)]
  [∀ k, AddCommGroup (N' k)] [∀ k, Module R (N' k)]
  {Q : ∀ k, RootPairing (ι' k) R (M' k) (N' k)} (e : ∀ k, (P k).Equiv (Q k))

/-- **Equivalences of the factors** give an equivalence of orthogonal sums of root pairings. -/
noncomputable def pi : (RootPairing.pi P).Equiv (RootPairing.pi Q) :=
  ofWeightEquiv _ _ (LinearEquiv.piCongrRight fun k ↦ (e k).weightEquiv)
    (_root_.Equiv.sigmaCongrRight fun k ↦ (e k).indexEquiv)
    (fun ⟨k, i⟩ ↦ funext fun l ↦ by
      rcases eq_or_ne l k with rfl | hl
      · simpa using (e l).toHom.root_weightMap_apply _ _ i
      · simp [hl])
    (fun ⟨k, i⟩ x ↦ by simpa [coroot'] using (e k).toHom.coroot'_weightMap i (x k))

@[simp]
theorem weightEquiv_pi :
    (pi e).weightEquiv = LinearEquiv.piCongrRight fun k ↦ (e k).weightEquiv :=
  weightEquiv_ofWeightEquiv ..

@[simp]
theorem indexEquiv_pi :
    (pi e).indexEquiv = _root_.Equiv.sigmaCongrRight fun k ↦ (e k).indexEquiv :=
  indexEquiv_ofWeightEquiv ..

/-- The equivalence of orthogonal sums acts on coweights factor by factor. -/
@[simp]
theorem coweightEquiv_pi :
    (pi e).coweightEquiv = LinearEquiv.piCongrRight fun k ↦ (e k).coweightEquiv := by
  -- Both sides have the same pairing with every weight of the first sum.
  refine LinearEquiv.ext fun y ↦ (RootPairing.pi P).flip.toPerfPair.injective
    (LinearMap.ext fun x ↦ ?_)
  have h := (pi e).toLinearMap_weightEquiv x y
  simp only [weightEquiv_pi, toLinearMap_pi_apply, LinearEquiv.piCongrRight_apply,
    toLinearMap_weightEquiv] at h
  simpa using h.symm

@[simp]
theorem weightMap_pi_apply (x : ∀ k, M k) (k : κ) :
    (pi e).weightMap x k = (e k).weightMap (x k) := by
  rw [← weightEquiv_apply, weightEquiv_pi, LinearEquiv.piCongrRight_apply, weightEquiv_apply]

@[simp]
theorem coweightMap_pi_apply (y : ∀ k, N' k) (k : κ) :
    (pi e).coweightMap y k = (e k).coweightMap (y k) := by
  rw [← coweightEquiv_apply, coweightEquiv_pi, LinearEquiv.piCongrRight_apply,
    coweightEquiv_apply]

/-- The equivalence given by composites of equivalences of the factors is the composite of the
equivalences of the orthogonal sums. -/
@[simp]
theorem pi_comp {ι'' M'' N'' : κ → Type*} [∀ k, AddCommGroup (M'' k)] [∀ k, Module R (M'' k)]
    [∀ k, AddCommGroup (N'' k)] [∀ k, Module R (N'' k)]
    {S : ∀ k, RootPairing (ι'' k) R (M'' k) (N'' k)} (g : ∀ k, (Q k).Equiv (S k)) :
    pi (fun k ↦ (g k).comp (e k)) = (pi g).comp (pi e) :=
  Equiv.ext (LinearMap.ext fun x ↦ funext fun k ↦ by simp)
    (LinearMap.ext fun y ↦ funext fun k ↦ by simp) (_root_.Equiv.ext fun ⟨k, i⟩ ↦ by simp)

/-- The equivalence given by the inverses of equivalences of the factors is the inverse of the
equivalence of the orthogonal sums. -/
@[simp]
theorem pi_symm : pi (fun k ↦ Equiv.symm _ _ (e k)) = Equiv.symm _ _ (pi e) :=
  Equiv.ext (LinearMap.ext fun x ↦ funext fun k ↦ by simp)
    (LinearMap.ext fun y ↦ funext fun k ↦ by simp) (_root_.Equiv.ext fun ⟨k, i⟩ ↦ by
      simp [_root_.Equiv.eq_symm_apply])

end

variable (P) in
/-- The identities of the factors give the identity of the orthogonal sum. -/
@[simp]
theorem pi_id : pi (fun k ↦ Equiv.id (P k)) = Equiv.id (RootPairing.pi P) :=
  Equiv.ext (LinearMap.ext fun x ↦ funext fun k ↦ by simp)
    (LinearMap.ext fun y ↦ funext fun k ↦ by simp) (_root_.Equiv.ext fun ⟨k, i⟩ ↦ by simp)

variable (P) in
/-- **The automorphisms of the factors act on the orthogonal sum** of root pairings. -/
noncomputable def piAut : (∀ k, (P k).Aut) →* (RootPairing.pi P).Aut :=
  .mk' (fun f ↦ pi f) fun f g ↦ pi_comp g f

theorem piAut_apply (f : ∀ k, (P k).Aut) : piAut P f = pi f :=
  (rfl)

@[simp]
theorem weightEquiv_piAut (f : ∀ k, (P k).Aut) :
    (piAut P f).weightEquiv = LinearEquiv.piCongrRight fun k ↦ (f k).weightEquiv :=
  weightEquiv_pi f

@[simp]
theorem coweightEquiv_piAut (f : ∀ k, (P k).Aut) :
    (piAut P f).coweightEquiv = LinearEquiv.piCongrRight fun k ↦ (f k).coweightEquiv :=
  coweightEquiv_pi f

/-- An automorphism of the factors acts on the weights of the orthogonal sum factor by factor. -/
@[simp]
theorem piAut_smul (f : ∀ k, (P k).Aut) (x : ∀ k, M k) : piAut P f • x = fun k ↦ f k • x k := by
  rw [← weightHom_apply_eq_smul, weightHom_apply, weightEquiv_piAut]
  ext k
  rw [LinearEquiv.piCongrRight_apply, ← weightHom_apply, weightHom_apply_eq_smul]

@[simp]
theorem indexEquiv_piAut_apply (f : ∀ k, (P k).Aut) (i : Σ k, ι k) :
    (piAut P f).indexEquiv i = ⟨i.1, (f i.1).indexEquiv i.2⟩ := by
  simp [piAut_apply]

variable (P) in
/-- The product of the automorphism groups of the factors acts faithfully on the orthogonal sum. -/
theorem piAut_injective : Injective (piAut P) := fun f g h ↦ funext fun k ↦
  weightHom_injective _ <| LinearEquiv.ext fun x ↦ by
    have hx := congr(($h • Pi.single k x) k)
    simp only [piAut_smul, Pi.single_eq_same] at hx
    rwa [← weightHom_apply_eq_smul, ← weightHom_apply_eq_smul] at hx

/-- **Duality acts factor by factor.** On the coweights of an orthogonal sum, the dual of an
automorphism that comes from automorphisms `f k` of the factors acts on the factor `k` by the dual
of `f k`. -/
theorem autFlip_piAut_smul (f : ∀ k, (P k).Aut) (y : ∀ k, N k) :
    autFlip _ (piAut P f) • y = fun k ↦ autFlip (P k) (f k) • y k := by
  ext k
  simp only [autFlip_smul_coweight, coweightEquiv_piAut, LinearEquiv.piCongrRight_symm,
    LinearEquiv.piCongrRight_apply]

/-- The reflection in a root of the factor `k` acts on the orthogonal sum as the reflection in this
root on the factor `k` and as the identity on the other factors. -/
theorem piAut_mulSingle_reflection (i : Σ k, ι k) :
    piAut P (Pi.mulSingle i.1 (reflection (P i.1) i.2)) = reflection (RootPairing.pi P) i := by
  refine weightHom_injective _ (LinearEquiv.ext fun x ↦ ?_)
  rw [weightHom_apply_eq_smul, weightHom_apply_eq_smul, piAut_smul, reflection_smul,
    reflection_pi_apply]
  ext k
  obtain rfl | h := eq_or_ne k i.1
  · rw [Pi.mulSingle_eq_same, update_self, reflection_smul]
  · rw [Pi.mulSingle_eq_of_ne h, update_of_ne h, one_smul]

end Equiv

variable (P) in
/-- **The Weyl group of an orthogonal sum** of root pairings is the product of the Weyl groups of
the factors, acting factor by factor. -/
theorem weylGroup_pi :
    (RootPairing.pi P).weylGroup =
      (Subgroup.pi Set.univ fun k ↦ (P k).weylGroup).map (Equiv.piAut P) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.map_le_iff_le_comap.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    refine ⟨_, ?_, Equiv.piAut_mulSingle_reflection i⟩
    exact Subgroup.mulSingle_mem_pi _ _ |>.mpr fun _ ↦ (P i.1).reflection_mem_weylGroup i.2
  · refine Subgroup.pi_le_iff.mpr fun k ↦ Subgroup.map_le_iff_le_comap.mpr <|
      (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, rfl⟩
    have h := (RootPairing.pi P).reflection_mem_weylGroup ⟨k, i⟩
    rwa [← Equiv.piAut_mulSingle_reflection] at h

/-- An automorphism that acts factor by factor lies in the Weyl group of an orthogonal sum exactly
when it acts on every factor by an element of its Weyl group. -/
@[simp]
theorem piAut_mem_weylGroup_iff {f : ∀ k, (P k).Aut} :
    Equiv.piAut P f ∈ (RootPairing.pi P).weylGroup ↔ ∀ k, f k ∈ (P k).weylGroup := by
  rw [weylGroup_pi, Subgroup.mem_map_iff_mem (Equiv.piAut_injective P), Subgroup.mem_pi]
  simp

/-- An automorphism that comes from automorphisms of the factors preserves the base of the
orthogonal sum exactly when each of them preserves the base of its factor. -/
@[simp high] -- has to fire before `Base.mem_basedAut_iff`
theorem Base.piAut_mem_basedAut_iff {b : ∀ k, (P k).Base} {f : ∀ k, (P k).Aut} :
    Equiv.piAut P f ∈ (Base.pi b).basedAut ↔ ∀ k, f k ∈ (b k).basedAut := by
  simp only [mem_basedAut_iff_forall_mem_support, mem_support_pi_iff, Equiv.indexEquiv_piAut_apply]
  exact ⟨fun h k i hi ↦ h ⟨k, i⟩ hi, fun h i hi ↦ h _ _ hi⟩

namespace Base

variable (b : ∀ k, (P k).Base)

/-- **The based automorphisms of the factors act on the orthogonal sum** by based automorphisms. -/
noncomputable def piBasedAut : (∀ k, (b k).basedAut) →* (Base.pi b).basedAut :=
  ((Equiv.piAut P).comp (MonoidHom.piMap fun k ↦ (b k).basedAut.subtype)).codRestrict _
    fun f ↦ piAut_mem_basedAut_iff.2 fun k ↦ (f k).property

@[simp]
theorem coe_piBasedAut_apply (f : ∀ k, (b k).basedAut) :
    (piBasedAut b f : (RootPairing.pi P).Aut) = Equiv.piAut P fun k ↦ (f k : (P k).Aut) := by
  simp only [piBasedAut, MonoidHom.codRestrict_apply, MonoidHom.comp_apply]
  exact congrArg _ (funext fun k ↦ MonoidHom.piMap_apply _ _ k)

/-- The product of the groups of based automorphisms of the factors acts faithfully on the
orthogonal sum. -/
theorem piBasedAut_injective : Function.Injective (piBasedAut b) := fun f g h ↦
  funext fun k ↦ Subtype.ext <| congrFun (Equiv.piAut_injective P <|
    (coe_piBasedAut_apply b f).symm.trans ((congrArg Subtype.val h).trans
      (coe_piBasedAut_apply b g))) k

end Base

/-- **The dual of an action on an orthogonal sum**, on coweights: if `Γ` acts on the factors through
`μ k`, then the dual action is the dual of `μ k` on the factor `k`. -/
theorem dualGaloisAction_piAut_comp_pi_smul {Γ : Type*} [Monoid Γ] (μ : ∀ k, Γ →* (P k).Aut)
    (γ : Γ) (y : ∀ k, N k) :
    dualGaloisAction ((Equiv.piAut P).comp (MonoidHom.pi μ)) γ • y =
      fun k ↦ dualGaloisAction (μ k) γ • y k := by
  simp only [dualGaloisAction_apply]
  exact Equiv.autFlip_piAut_smul (fun k ↦ μ k γ) y

/-- An element acts trivially on the orthogonal sum exactly when it acts trivially on every
factor. -/
theorem ker_piAut_comp_pi {Γ : Type*} [Group Γ] (μ : ∀ k, Γ →* (P k).Aut) :
    ((Equiv.piAut P).comp (MonoidHom.pi μ)).ker = ⨅ k, (μ k).ker := by
  rw [MonoidHom.ker_comp_of_injective _ _ (Equiv.piAut_injective P), MonoidHom.ker_pi]

end RootPairing
