/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# The mapping cone and the mapping cocone of a null-homotopic composite

Let `a : X ⟶ E` and `b : E ⟶ T` be morphisms of cochain complexes, and let `h` be a cochain of
degree `-1` from `X` to `T` whose differential is `a ≫ b`. The null-homotopy `h` induces a morphism
`c : mappingCone a ⟶ T`, given by `(x, e) ↦ h x + b e`, and a morphism `l : X ⟶ mappingCocone b`,
given by `x ↦ (a x, -h x)`. This file identifies the mapping cone of `c` with the shift by `1` of
the mapping cone of `l`: in degree `n` both are the sum of `X.X (n + 2)`, `E.X (n + 1)` and `T.X n`,
with the differential `(x, e, t) ↦ (d x, -a x - d e, h x + b e + d t)`.

Hence, in an abelian category, `c` is a quasi-isomorphism exactly when `l` is. For a sequence
`X ⟶ E ⟶ T` with a chosen null-homotopy of the composite, this says that `T` is the homotopy
cofibre of `a` exactly when `X` is the homotopy fibre of `b`, up to quasi-isomorphism.

## Main definitions and results

* `CochainComplex.mappingCocone.mappingConeDescIso`: the isomorphism
  `mappingCone (mappingCone.desc a h b _) ≅ (mappingCone (mappingCocone.lift b a (-h) _))⟦1⟧`.
  It is the identity on each of the three summands, without signs, and the lemmas
  `inl_v_inl_v_mappingConeDescIso_hom_f`, `mappingConeDescIso_hom_f_fst_v` and their variants
  record its components and those of its inverse.
* `CochainComplex.mappingCocone.quasiIso_desc_iff_quasiIso_lift`: in an abelian category, the
  morphism from the mapping cone is a quasi-isomorphism exactly when the morphism to the mapping
  cocone is.
* `CochainComplex.mappingCone.desc_inl_inr` and `CochainComplex.mappingCocone.lift_fst_snd`: the
  morphism `c` is the identity for the standard null-homotopy of `X ⟶ E ⟶ mappingCone a`, and the
  morphism `l` is the identity for that of `mappingCocone b ⟶ E ⟶ T`.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.3.2.10, where cones of chain complexes give the
  fibre and cofibre sequences of a differential graded nerve.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

open HomComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- The morphism from the mapping cone of `φ` given by the standard null-homotopy
`mappingCone.inl φ` of `φ ≫ mappingCone.inr φ` is the identity. -/
@[simp]
lemma mappingCone.desc_inl_inr {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ] :
    mappingCone.desc φ (mappingCone.inl φ) (mappingCone.inr φ) (mappingCone.δ_inl φ) = 𝟙 _ := by
  ext n
  apply mappingCone.ext_from φ (n + 1) n rfl <;> simp

namespace mappingCocone

/-- The morphism to the mapping cocone of `φ` given by its two projections is the identity. -/
@[simp]
lemma lift_fst_snd {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ] :
    lift φ (fst φ) (snd φ) (by simp) = 𝟙 _ := by
  ext n
  apply ext_to φ n (n + -1) rfl <;> simp

section

variable [HasBinaryBiproducts C] {X E T : CochainComplex C ℤ} (a : X ⟶ E) (b : E ⟶ T)

/-- For arbitrary `c : mappingCone a ⟶ T` and `l : X ⟶ mappingCocone b`, the term of degree `n` of
the mapping cone of `c` and the term of degree `n + 1` of the mapping cone of `l` are both the sum
of `X.X (n + 2)`, `E.X (n + 1)` and `T.X n`. -/
private noncomputable def mappingConeXIso (c : mappingCone a ⟶ T) (l : X ⟶ mappingCocone b)
    (n : ℤ) : (mappingCone c).X n ≅ (mappingCone l).X (n + 1) where
  hom := (mappingCone.fst c).val.v n (n + 1) rfl ≫
        ((mappingCone.fst a).val.v (n + 1) (n + 1 + 1) rfl ≫
            (mappingCone.inl l).v (n + 1 + 1) (n + 1) (by lia) +
          (mappingCone.snd a).v (n + 1) (n + 1) (add_zero _) ≫
            (inl b).v (n + 1) (n + 1) (add_zero _) ≫ (mappingCone.inr l).f (n + 1)) +
      (mappingCone.snd c).v n n (add_zero _) ≫ (inr b).val.v n (n + 1) rfl ≫
        (mappingCone.inr l).f (n + 1)
  inv := (mappingCone.fst l).val.v (n + 1) (n + 1 + 1) rfl ≫
        (mappingCone.inl a).v (n + 1 + 1) (n + 1) (by lia) ≫
          (mappingCone.inl c).v (n + 1) n (by lia) +
      (mappingCone.snd l).v (n + 1) (n + 1) (add_zero _) ≫
        ((fst b).f (n + 1) ≫ (mappingCone.inr a).f (n + 1) ≫
            (mappingCone.inl c).v (n + 1) n (by lia) +
          (snd b).v (n + 1) n (by lia) ≫ (mappingCone.inr c).f n)
  hom_inv_id := by
    apply mappingCone.ext_from c (n + 1) n rfl
    · apply mappingCone.ext_from a (n + 1 + 1) (n + 1) rfl <;> simp
    · simp
  inv_hom_id := by
    apply mappingCone.ext_from l (n + 1 + 1) (n + 1) rfl
    · simp
    · apply ext_from b n (n + 1) rfl <;> simp

variable (h : Cochain X T (-1)) (hh : δ (-1) 0 h = Cochain.ofHom (a ≫ b))

private lemma mappingConeXIso_hom_comm (n : ℤ) :
    (mappingConeXIso a b (mappingCone.desc a h b hh) (lift b a (-h) (by simp [hh])) n).hom ≫
        (-(mappingCone (lift b a (-h) (by simp [hh]))).d (n + 1) (n + 1 + 1)) =
      (mappingCone (mappingCone.desc a h b hh)).d n (n + 1) ≫
        (mappingConeXIso a b (mappingCone.desc a h b hh) (lift b a (-h) (by simp [hh]))
          (n + 1)).hom := by
  apply mappingCone.ext_from _ (n + 1) n rfl
  · apply mappingCone.ext_from a (n + 1 + 1) (n + 1) rfl
    · simp [mappingConeXIso, mappingCone.inl_v_d_assoc _ (n + 1) n (n + 1 + 1) (by lia) (by lia),
        mappingCone.inl_v_d_assoc a (n + 1 + 1) (n + 1) (n + 1 + 1 + 1) (by lia) (by lia),
        mappingCone.inl_v_d _ (n + 1 + 1) (n + 1) (n + 1 + 1 + 1) (by lia) (by lia),
        lift_f _ _ _ _ (n + 1 + 1) (n + 1) (by lia)]
      abel
    · simp [mappingConeXIso, mappingCone.inl_v_d_assoc _ (n + 1) n (n + 1 + 1) (by lia) (by lia),
        inl_v_d_assoc b (n + 1) (n + 1 + 1) rfl]
      abel
  · simp [mappingConeXIso, inr_v_d_assoc b n (n + 1) (n + 1 + 1) rfl rfl]

/-- For morphisms of cochain complexes `a : X ⟶ E` and `b : E ⟶ T` and a null-homotopy `h` of
`a ≫ b`, the mapping cone of the induced morphism `mappingCone a ⟶ T` is the shift by `1` of the
mapping cone of the induced morphism `X ⟶ mappingCocone b`. In degree `n` the isomorphism is the
identity of the sum of `X.X (n + 2)`, `E.X (n + 1)` and `T.X n`. -/
noncomputable def mappingConeDescIso :
    mappingCone (mappingCone.desc a h b hh) ≅
      (mappingCone (lift b a (-h) (by simp [hh])))⟦(1 : ℤ)⟧ :=
  Hom.isoOfComponents (mappingConeXIso a b _ _) (by
    rintro n _ rfl
    simpa using mappingConeXIso_hom_comm a b h hh n)

private lemma mappingConeDescIso_hom_f (n : ℤ) :
    (mappingConeDescIso a b h hh).hom.f n =
      (mappingConeXIso a b (mappingCone.desc a h b hh) (lift b a (-h) (by simp [hh])) n).hom :=
  rfl

private lemma mappingConeDescIso_inv_f (n : ℤ) :
    (mappingConeDescIso a b h hh).inv.f n =
      (mappingConeXIso a b (mappingCone.desc a h b hh) (lift b a (-h) (by simp [hh])) n).inv :=
  rfl

/-- `mappingConeDescIso` sends the summand `X` to the summand `X`, by the identity. -/
@[reassoc (attr := simp)]
lemma inl_v_inl_v_mappingConeDescIso_hom_f (p q r : ℤ) (hpq : p + -1 = q) (hqr : q + -1 = r) :
    (mappingCone.inl a).v p q hpq ≫ (mappingCone.inl (mappingCone.desc a h b hh)).v q r hqr ≫
        (mappingConeDescIso a b h hh).hom.f r =
      (mappingCone.inl (lift b a (-h) (by simp [hh]))).v p (r + 1) (by lia) := by
  obtain rfl : q = r + 1 := by lia
  obtain rfl : p = r + 1 + 1 := by lia
  simp [mappingConeDescIso_hom_f, mappingConeXIso]

/-- `mappingConeDescIso` sends the summand `E` to the summand `E`, by the identity. -/
@[reassoc (attr := simp)]
lemma inr_f_inl_v_mappingConeDescIso_hom_f (p q : ℤ) (hpq : p + -1 = q) :
    (mappingCone.inr a).f p ≫ (mappingCone.inl (mappingCone.desc a h b hh)).v p q hpq ≫
        (mappingConeDescIso a b h hh).hom.f q =
      (inl b).v p (q + 1) (by lia) ≫
        (mappingCone.inr (lift b a (-h) (by simp [hh]))).f (q + 1) := by
  obtain rfl : p = q + 1 := by lia
  simp [mappingConeDescIso_hom_f, mappingConeXIso]

/-- `mappingConeDescIso` sends the summand `T` to the summand `T`, by the identity. -/
@[reassoc (attr := simp)]
lemma inr_f_mappingConeDescIso_hom_f (p : ℤ) :
    (mappingCone.inr (mappingCone.desc a h b hh)).f p ≫ (mappingConeDescIso a b h hh).hom.f p =
      (inr b).val.v p (p + 1) rfl ≫ (mappingCone.inr (lift b a (-h) (by simp [hh]))).f (p + 1) := by
  simp [mappingConeDescIso_hom_f, mappingConeXIso]

/-- The component of `mappingConeDescIso` in the summand `X` is the projection to `X`. -/
@[reassoc (attr := simp)]
lemma mappingConeDescIso_hom_f_fst_v (p q : ℤ) (hpq : p + 1 + 1 = q) :
    (mappingConeDescIso a b h hh).hom.f p ≫
        (mappingCone.fst (lift b a (-h) (by simp [hh]))).val.v (p + 1) q hpq =
      (mappingCone.fst (mappingCone.desc a h b hh)).val.v p (p + 1) rfl ≫
        (mappingCone.fst a).val.v (p + 1) q hpq := by
  subst hpq
  simp [mappingConeDescIso_hom_f, mappingConeXIso]

/-- The component of `mappingConeDescIso` in the summand `E` is the projection to `E`. -/
@[reassoc (attr := simp)]
lemma mappingConeDescIso_hom_f_snd_v_fst_f (p : ℤ) :
    (mappingConeDescIso a b h hh).hom.f p ≫
        (mappingCone.snd (lift b a (-h) (by simp [hh]))).v (p + 1) (p + 1) (add_zero _) ≫
        (fst b).f (p + 1) =
      (mappingCone.fst (mappingCone.desc a h b hh)).val.v p (p + 1) rfl ≫
        (mappingCone.snd a).v (p + 1) (p + 1) (add_zero _) := by
  simp [mappingConeDescIso_hom_f, mappingConeXIso]

/-- The component of `mappingConeDescIso` in the summand `T` is the projection to `T`. -/
@[reassoc (attr := simp)]
lemma mappingConeDescIso_hom_f_snd_v_snd_v (p q : ℤ) (hpq : p + 1 + -1 = q) :
    (mappingConeDescIso a b h hh).hom.f p ≫
        (mappingCone.snd (lift b a (-h) (by simp [hh]))).v (p + 1) (p + 1) (add_zero _) ≫
        (snd b).v (p + 1) q hpq =
      (mappingCone.snd (mappingCone.desc a h b hh)).v p q (by lia) := by
  obtain rfl : q = p := by lia
  simp [mappingConeDescIso_hom_f, mappingConeXIso]

/-- The inverse of `mappingConeDescIso` sends the summand `X` to the summand `X`, by the identity.
-/
@[reassoc (attr := simp)]
lemma inl_v_mappingConeDescIso_inv_f (p q : ℤ) (hpq : p + -1 = q + 1) :
    (mappingCone.inl (lift b a (-h) (by simp [hh]))).v p (q + 1) hpq ≫
        (mappingConeDescIso a b h hh).inv.f q =
      (mappingCone.inl a).v p (q + 1) hpq ≫
        (mappingCone.inl (mappingCone.desc a h b hh)).v (q + 1) q (by lia) := by
  obtain rfl : p = q + 1 + 1 := by lia
  simp [mappingConeDescIso_inv_f, mappingConeXIso]

/-- The inverse of `mappingConeDescIso` sends the summand `E` to the summand `E`, by the identity.
-/
@[reassoc (attr := simp)]
lemma inl_v_inr_f_mappingConeDescIso_inv_f (p : ℤ) :
    (inl b).v (p + 1) (p + 1) (add_zero _) ≫
        (mappingCone.inr (lift b a (-h) (by simp [hh]))).f (p + 1) ≫
        (mappingConeDescIso a b h hh).inv.f p =
      (mappingCone.inr a).f (p + 1) ≫
        (mappingCone.inl (mappingCone.desc a h b hh)).v (p + 1) p (by lia) := by
  simp [mappingConeDescIso_inv_f, mappingConeXIso]

/-- The inverse of `mappingConeDescIso` sends the summand `T` to the summand `T`, by the identity.
-/
@[reassoc (attr := simp)]
lemma inr_v_inr_f_mappingConeDescIso_inv_f (p : ℤ) :
    (inr b).val.v p (p + 1) rfl ≫ (mappingCone.inr (lift b a (-h) (by simp [hh]))).f (p + 1) ≫
        (mappingConeDescIso a b h hh).inv.f p =
      (mappingCone.inr (mappingCone.desc a h b hh)).f p := by
  simp [mappingConeDescIso_inv_f, mappingConeXIso]

/-- The component of the inverse of `mappingConeDescIso` in the summand `X` is the projection to
`X`. -/
@[reassoc (attr := simp)]
lemma mappingConeDescIso_inv_f_fst_v_fst_v (p q r : ℤ) (hpq : p + 1 = q) (hqr : q + 1 = r) :
    (mappingConeDescIso a b h hh).inv.f p ≫
        (mappingCone.fst (mappingCone.desc a h b hh)).val.v p q hpq ≫
        (mappingCone.fst a).val.v q r hqr =
      (mappingCone.fst (lift b a (-h) (by simp [hh]))).val.v (p + 1) r (by lia) := by
  subst hpq hqr
  simp [mappingConeDescIso_inv_f, mappingConeXIso]

/-- The component of the inverse of `mappingConeDescIso` in the summand `E` is the projection to
`E`. -/
@[reassoc (attr := simp)]
lemma mappingConeDescIso_inv_f_fst_v_snd_v (p q : ℤ) (hpq : p + 1 = q) :
    (mappingConeDescIso a b h hh).inv.f p ≫
        (mappingCone.fst (mappingCone.desc a h b hh)).val.v p q hpq ≫
        (mappingCone.snd a).v q q (add_zero q) =
      (mappingCone.snd (lift b a (-h) (by simp [hh]))).v (p + 1) q (by lia) ≫ (fst b).f q := by
  subst hpq
  simp [mappingConeDescIso_inv_f, mappingConeXIso]

/-- The component of the inverse of `mappingConeDescIso` in the summand `T` is the projection to
`T`. -/
@[reassoc (attr := simp)]
lemma mappingConeDescIso_inv_f_snd_v (p : ℤ) :
    (mappingConeDescIso a b h hh).inv.f p ≫
        (mappingCone.snd (mappingCone.desc a h b hh)).v p p (add_zero p) =
      (mappingCone.snd (lift b a (-h) (by simp [hh]))).v (p + 1) (p + 1) (add_zero _) ≫
        (snd b).v (p + 1) p (by lia) := by
  simp [mappingConeDescIso_inv_f, mappingConeXIso]

end

/-- Let `a : X ⟶ E` and `b : E ⟶ T` be morphisms of cochain complexes in an abelian category, and
let `h` be a null-homotopy of `a ≫ b`. The induced morphism `mappingCone a ⟶ T` is a
quasi-isomorphism exactly when the induced morphism `X ⟶ mappingCocone b` is. -/
theorem quasiIso_desc_iff_quasiIso_lift {C : Type*} [Category* C] [Abelian C]
    {X E T : CochainComplex C ℤ} (a : X ⟶ E) (b : E ⟶ T) (h : Cochain X T (-1))
    (hh : δ (-1) 0 h = Cochain.ofHom (a ≫ b)) :
    QuasiIso (mappingCone.desc a h b hh) ↔ QuasiIso (lift b a (-h) (by simp [hh])) := by
  rw [quasiIso_iff_acyclic_mappingCone (lift _ _ _ _), ← acyclic_shift_iff _ 1,
    quasiIso_iff_acyclic_mappingCone]
  exact ⟨fun H i ↦ (H i).of_iso (mappingConeDescIso a b h hh),
    fun H i ↦ (H i).of_iso (mappingConeDescIso a b h hh).symm⟩

end mappingCocone

end CochainComplex
