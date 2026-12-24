/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Analysis.Normed.Ring.IsBounded

/-!
# Direct limits of seminormed rings along contractive homomorphisms

Let `(A i, f i j)` be a directed system of seminormed rings whose transition maps do not increase
the norm. The algebraic direct limit carries the *infimum seminorm*: the seminorm of an element is
the infimum of the norms of its representatives, or equivalently, for the class of `a : A i`, the
infimum of `‖f i j a‖` over the later stages `j`. It can vanish on nonzero elements, also when all
`A i` are normed rings.

The type synonym `TauCeti.SeminormedDirectLimit f hf` is the algebraic direct limit with this
seminorm. It is the colimit of the system among seminormed rings with contractive homomorphisms,
and its separated completion `UniformSpace.Completion (SeminormedDirectLimit f hf)` is the colimit
among complete normed rings with contractive homomorphisms
(`TauCeti.SeminormedDirectLimit.existsUnique_completion_lift`).

## Main definitions

* `DirectLimit.ringSeminorm`: the infimum seminorm on the algebraic direct limit.
* `TauCeti.SeminormedDirectLimit`: the algebraic direct limit as a seminormed ring, identified with
  `DirectLimit A f` by `TauCeti.SeminormedDirectLimit.ringEquiv`.
* `TauCeti.SeminormedDirectLimit.of`: the canonical homomorphism from a stage.
* `TauCeti.SeminormedDirectLimit.lift`: the homomorphism out of the direct limit induced by a
  compatible family.
* `TauCeti.SeminormedDirectLimit.map`: the homomorphism of direct limits induced by a morphism of
  directed systems. It is functorial (`TauCeti.SeminormedDirectLimit.map_id`,
  `TauCeti.SeminormedDirectLimit.map_comp`).

## Main results

* `DirectLimit.ringSeminorm_mk`, `TauCeti.SeminormedDirectLimit.norm_of`: the seminorm of the class
  of `a : A i` is the infimum of the norms of the images of `a` in the later stages.
* `TauCeti.SeminormedDirectLimit.norm_lift_le`: the homomorphism induced by a compatible family of
  contractive homomorphisms is contractive.
* `TauCeti.SeminormedDirectLimit.existsUnique_completion_lift`: the universal property of the
  completed direct limit.

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Proposition 2.4,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
-/

public section

noncomputable section

open UniformSpace

namespace DirectLimit

/-! ### The infimum seminorm -/

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {A : ι → Type*}
  [∀ i, NonUnitalSeminormedRing (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]

/-- The infimum of the norms of the representatives of an element of the direct limit. -/
private def infNorm (z : DirectLimit A f) : ℝ :=
  ⨅ p : {p : Σ i, A i // (⟦p⟧ : DirectLimit A f) = z}, ‖p.val.2‖

private theorem infNorm_le {z : DirectLimit A f} {i : ι} {a : A i}
    (h : (⟦⟨i, a⟩⟧ : DirectLimit A f) = z) : infNorm z ≤ ‖a‖ :=
  ciInf_le (f := fun p : {p : Σ i, A i // (⟦p⟧ : DirectLimit A f) = z} ↦ ‖p.val.2‖)
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨⟨i, a⟩, h⟩

private instance (z : DirectLimit A f) :
    Nonempty {p : Σ i, A i // (⟦p⟧ : DirectLimit A f) = z} := by
  obtain ⟨i, a, h⟩ := DirectLimit.exists_eq_mk f z
  exact ⟨⟨⟨i, a⟩, h.symm⟩⟩

private theorem le_infNorm {z : DirectLimit A f} {c : ℝ}
    (h : ∀ i (a : A i), (⟦⟨i, a⟩⟧ : DirectLimit A f) = z → c ≤ ‖a‖) : c ≤ infNorm z :=
  le_ciInf fun p ↦ h _ _ p.property

/-- Two representatives can be moved to a common stage without increasing their norms. -/
private theorem exists_common (hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖) {i j : ι} (a : A i)
    (b : A j) :
    ∃ k, ∃ a' b' : A k, (⟦⟨k, a'⟩⟧ : DirectLimit A f) = ⟦⟨i, a⟩⟧ ∧
      (⟦⟨k, b'⟩⟧ : DirectLimit A f) = ⟦⟨j, b⟩⟧ ∧ ‖a'‖ ≤ ‖a‖ ∧ ‖b'‖ ≤ ‖b‖ := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨k, f i k hik a, f j k hjk b, DirectLimit.mk_apply .., DirectLimit.mk_apply ..,
    hf .., hf ..⟩

variable [Nonempty ι] [∀ i j (h : i ≤ j), NonUnitalRingHomClass (T h) (A i) (A j)]

private theorem infNorm_neg_le (z : DirectLimit A f) : infNorm (-z) ≤ infNorm z :=
  le_infNorm fun i a ha ↦
    (infNorm_le (a := -a) (by rw [← DirectLimit.neg_def, ha])).trans_eq (norm_neg a)

variable (hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖)

/-- The infimum seminorm on the direct limit of a directed system of seminormed rings whose
transition maps do not increase the norm: the value at `z` is the infimum of the norms of the
representatives of `z`. -/
def ringSeminorm : RingSeminorm (DirectLimit A f) where
  toFun := infNorm
  map_zero' := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact le_antisymm ((infNorm_le (DirectLimit.zero_def i).symm).trans_eq norm_zero)
      (le_infNorm fun _ _ _ ↦ norm_nonneg _)
  add_le' z w := le_ciInf_add_ciInf fun ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ ↦ by
    obtain ⟨k, a', b', ha', hb', hna, hnb⟩ := exists_common hf a b
    calc infNorm (z + w) ≤ ‖a' + b'‖ :=
          infNorm_le (by rw [← DirectLimit.add_def, ha', hb', ha, hb])
      _ ≤ ‖a'‖ + ‖b'‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ := add_le_add hna hnb
  neg' z := le_antisymm (infNorm_neg_le z) (by simpa using infNorm_neg_le (-z))
  mul_le' z w := by
    refine (le_ciInf fun ⟨⟨i, a⟩, ha⟩ ↦ ?_).trans_eq
      (Real.iInf_mul_of_nonneg (le_infNorm fun _ _ _ ↦ norm_nonneg _) _).symm
    refine (le_ciInf fun ⟨⟨j, b⟩, hb⟩ ↦ ?_).trans_eq
      (Real.mul_iInf_of_nonneg (norm_nonneg a) _).symm
    obtain ⟨k, a', b', ha', hb', hna, hnb⟩ := exists_common hf a b
    calc infNorm (z * w) ≤ ‖a' * b'‖ :=
          infNorm_le (by rw [← DirectLimit.mul_def, ha', hb', ha, hb])
      _ ≤ ‖a'‖ * ‖b'‖ := norm_mul_le _ _
      _ ≤ ‖a‖ * ‖b‖ := mul_le_mul hna hnb (norm_nonneg _) (norm_nonneg _)

/-- The infimum seminorm of an element is at most the norm of each of its representatives. -/
theorem ringSeminorm_mk_le (i : ι) (a : A i) : ringSeminorm hf ⟦⟨i, a⟩⟧ ≤ ‖a‖ :=
  infNorm_le rfl

/-- A lower bound for the norms of all representatives of an element bounds its infimum
seminorm. -/
theorem le_ringSeminorm {z : DirectLimit A f} {c : ℝ}
    (h : ∀ i (a : A i), (⟦⟨i, a⟩⟧ : DirectLimit A f) = z → c ≤ ‖a‖) : c ≤ ringSeminorm hf z :=
  le_infNorm h

/-- The infimum seminorm of the class of `a : A i` is the infimum of the norms of the images of `a`
in the later stages. -/
theorem ringSeminorm_mk (i : ι) (a : A i) :
    ringSeminorm hf ⟦⟨i, a⟩⟧ = ⨅ j : {j // i ≤ j}, ‖f i j j.property a‖ := by
  have : Nonempty {j // i ≤ j} := ⟨⟨i, le_rfl⟩⟩
  refine le_antisymm (le_ciInf fun j ↦ ?_) (le_ringSeminorm hf fun j b hb ↦ ?_)
  · rw [← DirectLimit.mk_apply (f := f) i j a j.property]
    exact ringSeminorm_mk_le hf _ _
  · obtain ⟨k, hjk, hik, hk⟩ := Quotient.eq.1 hb
    calc ⨅ j : {j // i ≤ j}, ‖f i j j.property a‖ ≤ ‖f i k hik a‖ :=
          ciInf_le (f := fun j : {j // i ≤ j} ↦ ‖f i j j.property a‖)
            ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨k, hik⟩
      _ = ‖f j k hjk b‖ := congrArg norm hk.symm
      _ ≤ ‖b‖ := hf ..

end DirectLimit

namespace TauCeti

/-! ### The direct limit as a seminormed ring -/

section SeminormedRing

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {A : ι → Type*} [∀ i, SeminormedRing (A i)]

/-- The direct limit of a directed system of seminormed rings along homomorphisms that do not
increase the norm. It carries the infimum seminorm `DirectLimit.ringSeminorm`. The proof `hf` is
an argument of the type because the triangle inequality for the infimum seminorm needs it. -/
def SeminormedDirectLimit (f : ∀ i j, i ≤ j → A i →+* A j) [DirectedSystem A (f · · ·)]
    (_hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖) : Type _ :=
  DirectLimit A f

namespace SeminormedDirectLimit

variable [Nonempty ι] {f : ∀ i j, i ≤ j → A i →+* A j} [DirectedSystem A (f · · ·)]
  {hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖}

instance : SeminormedRing (SeminormedDirectLimit f hf) :=
  letI : SeminormedRing (DirectLimit A f) := (DirectLimit.ringSeminorm hf).toSeminormedRing
  inferInstanceAs (SeminormedRing (DirectLimit A f))

variable (f hf) in
/-- The identification of the seminormed type synonym with the algebraic direct limit. -/
def ringEquiv : SeminormedDirectLimit f hf ≃+* DirectLimit A f where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The seminorm of the direct limit is the infimum seminorm. -/
theorem norm_def (z : SeminormedDirectLimit f hf) :
    ‖z‖ = DirectLimit.ringSeminorm hf (ringEquiv f hf z) :=
  (rfl)

variable (f hf) in
/-- The canonical homomorphism from a stage into the direct limit. -/
def of (i : ι) : A i →+* SeminormedDirectLimit f hf :=
  ((ringEquiv f hf).symm : DirectLimit A f →+* SeminormedDirectLimit f hf).comp
    (DirectLimit.Ring.of A f i)

/-- Under the identification with the algebraic direct limit, the canonical map sends `a : A i` to
its class. -/
@[simp]
theorem ringEquiv_of (i : ι) (a : A i) : ringEquiv f hf (of f hf i a) = ⟦⟨i, a⟩⟧ :=
  (rfl)

/-- Under the identification with the algebraic direct limit, the class of `a : A i` is the image
of `a` under the canonical map. -/
@[simp]
theorem ringEquiv_symm_mk (i : ι) (a : A i) : (ringEquiv f hf).symm ⟦⟨i, a⟩⟧ = of f hf i a :=
  (rfl)

/-- The canonical maps are compatible with the transition maps. -/
@[simp]
theorem of_f {i j : ι} (h : i ≤ j) (a : A i) : of f hf j (f i j h a) = of f hf i a :=
  (ringEquiv f hf).injective <| by
    simpa only [ringEquiv_of] using DirectLimit.mk_apply (f := f) i j a h

/-- Two elements of the direct limit come from a common stage. -/
theorem exists_of₂ (z w : SeminormedDirectLimit f hf) :
    ∃ i a b, of f hf i a = z ∧ of f hf i b = w := by
  obtain ⟨i, a, b, ha, hb⟩ :=
    DirectLimit.exists_eq_mk₂ f (ringEquiv f hf z) (ringEquiv f hf w)
  exact ⟨i, a, b, (ringEquiv f hf).injective (by rw [ha, ringEquiv_of]),
    (ringEquiv f hf).injective (by rw [hb, ringEquiv_of])⟩

/-- Every element of the direct limit comes from some stage. -/
theorem exists_of (z : SeminormedDirectLimit f hf) : ∃ i a, of f hf i a = z := by
  obtain ⟨i, a, -, h, -⟩ := exists_of₂ z z
  exact ⟨i, a, h⟩

/-- The canonical maps do not increase the norm. -/
theorem norm_of_le (i : ι) (a : A i) : ‖of f hf i a‖ ≤ ‖a‖ := by
  rw [norm_def, ringEquiv_of]
  exact DirectLimit.ringSeminorm_mk_le hf i a

/-- A lower bound for the norms of all representatives of an element bounds its norm. -/
theorem le_norm_of_forall {z : SeminormedDirectLimit f hf} {c : ℝ}
    (h : ∀ i (a : A i), of f hf i a = z → c ≤ ‖a‖) : c ≤ ‖z‖ := by
  rw [norm_def]
  exact DirectLimit.le_ringSeminorm hf fun i a ha ↦
    h i a ((ringEquiv f hf).injective (by rw [ringEquiv_of, ha]))

/-- The norm of the image of `a : A i` is the infimum of the norms of its images in the later
stages. -/
theorem norm_of (i : ι) (a : A i) :
    ‖of f hf i a‖ = ⨅ j : {j // i ≤ j}, ‖f i j j.property a‖ := by
  rw [norm_def, ringEquiv_of, DirectLimit.ringSeminorm_mk]

/-! ### The universal property -/

section Lift

variable {B : Type*}

/-- Two homomorphisms out of the direct limit agree when they agree on every stage. -/
@[ext]
theorem hom_ext [NonAssocSemiring B] {φ ψ : SeminormedDirectLimit f hf →+* B}
    (h : ∀ i, φ.comp (of f hf i) = ψ.comp (of f hf i)) : φ = ψ := by
  ext z
  obtain ⟨i, a, rfl⟩ := exists_of z
  exact RingHom.congr_fun (h i) a

section NonAssocSemiring

variable [NonAssocSemiring B] (g : ∀ i, A i →+* B) (hg : ∀ i j h a, g j (f i j h a) = g i a)

/-- The homomorphism out of the direct limit induced by a compatible family of homomorphisms. -/
def lift : SeminormedDirectLimit f hf →+* B :=
  (DirectLimit.Ring.lift A f B g hg).comp
    (ringEquiv f hf : SeminormedDirectLimit f hf →+* DirectLimit A f)

@[simp]
theorem lift_of (i : ι) (a : A i) : lift (hf := hf) g hg (of f hf i a) = g i a :=
  (rfl)

@[simp]
theorem lift_comp_of (i : ι) : (lift (hf := hf) g hg).comp (of f hf i) = g i :=
  RingHom.ext fun a ↦ lift_of (hf := hf) g hg i a

end NonAssocSemiring

/-- The homomorphism induced by a compatible family of homomorphisms that do not increase the norm
does not increase the norm. -/
theorem norm_lift_le [SeminormedRing B] (g : ∀ i, A i →+* B)
    (hg : ∀ i j h a, g j (f i j h a) = g i a) (hgn : ∀ i a, ‖g i a‖ ≤ ‖a‖)
    (z : SeminormedDirectLimit f hf) : ‖lift g hg z‖ ≤ ‖z‖ :=
  le_norm_of_forall fun i a ha ↦ by
    rw [← ha, lift_of]
    exact hgn i a

/-- **The universal property of the completed direct limit.** A compatible family of homomorphisms
into a complete normed ring that do not increase the norm extends uniquely to such a homomorphism
on the completion of the direct limit. -/
theorem existsUnique_completion_lift [NormedRing B] [CompleteSpace B] (g : ∀ i, A i →+* B)
    (hg : ∀ i j h a, g j (f i j h a) = g i a) (hgn : ∀ i a, ‖g i a‖ ≤ ‖a‖) :
    ∃! φ : Completion (SeminormedDirectLimit f hf) →+* B,
      (∀ x, ‖φ x‖ ≤ ‖x‖) ∧ ∀ i a, φ (of f hf i a) = g i a := by
  have hl := RingHom.continuous_of_norm_le (norm_lift_le (hf := hf) g hg hgn)
  refine ⟨Completion.extensionHom (lift g hg) hl, ⟨fun x ↦ ?_, fun i a ↦ ?_⟩, ?_⟩
  · induction x using Completion.induction_on with
    | hp => exact isClosed_le Completion.continuous_extension.norm continuous_norm
    | ih z => simpa only [Completion.extensionHom_coe, Completion.norm_coe] using
        norm_lift_le g hg hgn z
  · rw [Completion.extensionHom_coe, lift_of]
  · rintro ψ ⟨hψ, hψg⟩
    refine RingHom.coe_inj
      (Completion.ext (RingHom.continuous_of_norm_le hψ) Completion.continuous_extension ?_)
    intro z
    obtain ⟨i, a, rfl⟩ := exists_of z
    exact (hψg i a).trans ((Completion.extensionHom_coe _ hl _).trans (lift_of g hg i a)).symm

end Lift

/-! ### Functoriality -/

section Map

variable {A' : ι → Type*} [∀ i, SeminormedRing (A' i)] {f' : ∀ i j, i ≤ j → A' i →+* A' j}
  [DirectedSystem A' (f' · · ·)] {hf' : ∀ i j h (a : A' i), ‖f' i j h a‖ ≤ ‖a‖}
  (φ : ∀ i, A i →+* A' i) (hφ : ∀ i j h a, φ j (f i j h a) = f' i j h (φ i a))

/-- The homomorphism of direct limits induced by a morphism of directed systems. -/
def map : SeminormedDirectLimit f hf →+* SeminormedDirectLimit f' hf' :=
  lift (fun i ↦ (of f' hf' i).comp (φ i)) fun i j h a ↦ by simp [hφ]

@[simp]
theorem map_of (i : ι) (a : A i) :
    map (hf := hf) (hf' := hf') φ hφ (of f hf i a) = of f' hf' i (φ i a) :=
  lift_of ..

@[simp]
theorem map_comp_of (i : ι) :
    (map (hf := hf) (hf' := hf') φ hφ).comp (of f hf i) = (of f' hf' i).comp (φ i) :=
  lift_comp_of ..

/-- The identity morphism of a directed system induces the identity of the direct limit. -/
@[simp]
theorem map_id :
    map (hf := hf) (hf' := hf) (fun i ↦ RingHom.id (A i)) (fun _ _ _ _ ↦ rfl) =
      RingHom.id (SeminormedDirectLimit f hf) :=
  hom_ext fun i ↦ by rw [map_comp_of, RingHom.comp_id, RingHom.id_comp]

/-- The homomorphism of direct limits induced by a composite of morphisms of directed systems is
the composite of the induced homomorphisms. -/
@[simp]
theorem map_comp {A'' : ι → Type*} [∀ i, SeminormedRing (A'' i)]
    {f'' : ∀ i j, i ≤ j → A'' i →+* A'' j} [DirectedSystem A'' (f'' · · ·)]
    {hf'' : ∀ i j h (a : A'' i), ‖f'' i j h a‖ ≤ ‖a‖} (ψ : ∀ i, A' i →+* A'' i)
    (hψ : ∀ i j h a, ψ j (f' i j h a) = f'' i j h (ψ i a)) :
    (map (hf := hf') (hf' := hf'') ψ hψ).comp (map (hf := hf) φ hφ) =
      map (fun i ↦ (ψ i).comp (φ i)) fun i j h a ↦ by simp [hφ, hψ] :=
  hom_ext fun i ↦ RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, map_of]

/-- A morphism of directed systems that does not increase the norms induces a homomorphism of
direct limits that does not increase the norm. -/
theorem norm_map_le (hφn : ∀ i a, ‖φ i a‖ ≤ ‖a‖) (z : SeminormedDirectLimit f hf) :
    ‖map (hf' := hf') φ hφ z‖ ≤ ‖z‖ :=
  norm_lift_le _ _ (fun i a ↦ (norm_of_le i (φ i a)).trans (hφn i a)) z

end Map

end SeminormedDirectLimit

end SeminormedRing

/-- The direct limit of commutative seminormed rings is commutative. -/
instance SeminormedDirectLimit.instSeminormedCommRing {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {A : ι → Type*} [∀ i, SeminormedCommRing (A i)]
    {f : ∀ i j, i ≤ j → A i →+* A j} [DirectedSystem A (f · · ·)]
    {hf : ∀ i j h (a : A i), ‖f i j h a‖ ≤ ‖a‖} :
    SeminormedCommRing (SeminormedDirectLimit f hf) where
  mul_comm z w := by
    obtain ⟨i, a, b, rfl, rfl⟩ := exists_of₂ z w
    rw [← map_mul, mul_comm, map_mul]

end TauCeti
