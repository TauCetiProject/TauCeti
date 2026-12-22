/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick

/-!
# Unitary restriction for a pair of general linear groups

For a representation of `GL_m(ℂ) × GL_n(ℂ)`, rationality on each factor suffices for
Weyl's unitarian trick: restricting to `U(m) × U(n)` preserves the subrepresentation lattice
and detects intertwining. This is the restriction argument in polynomial Howe duality
(R. Howe, *Perspectives on invariant theory*, §2.1); the single-factor results used here are
`TauCeti.IsRationalRep.apply_mem_of_forall_unitary` and
`TauCeti.IsRationalRep.isIntertwiningMap_of_comp_toUnits`.
-/

public section

open Matrix

/-- An element `(g, h)` of a product acts as `(g, 1)` after `(1, h)`. -/
theorem Representation.prod_apply_eq {k G H V : Type*} [CommSemiring k] [Monoid G] [Monoid H]
    [AddCommMonoid V] [Module k V] (ρ : Representation k (G × H) V) (g : G) (h : H) (v : V) :
    ρ (g, h) v = ρ (g, 1) (ρ (1, h) v) := by
  rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

namespace TauCeti

local notation "G[" n "]" => GL (Fin n) ℂ
local notation "U[" n "]" => Matrix.unitaryGroup (Fin n) ℂ
local notation "uIn[" m "," n "]" => MonoidHom.prodMap
  (Unitary.toUnits : U[m] →* G[m]) (Unitary.toUnits : U[n] →* G[n])

variable {m n : ℕ} {V W : Type*} [AddCommMonoid V] [Module ℂ V]
  [AddCommMonoid W] [Module ℂ W]
variable {ρ : Representation ℂ (G[m] × G[n]) V} {σ : Representation ℂ (G[m] × G[n]) W}

/-- A representation rational on both factors of a product of complex general linear groups
has the same subrepresentations as its restriction to the product of the unitary groups. -/
def unitaryProdSubrepresentationOrderIso
    (h₁ : IsRationalRep (ρ.comp (MonoidHom.inl G[m] G[n])))
    (h₂ : IsRationalRep (ρ.comp (MonoidHom.inr G[m] G[n]))) :
    Subrepresentation (ρ.comp uIn[m,n]) ≃o Subrepresentation ρ where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun (g, h) v hv ↦ by
        let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
        have hh : ρ (1, h) v ∈ S.toSubmodule :=
          h₂.apply_mem_of_forall_unitary
            (fun u _ hw ↦ by simpa using S.apply_mem_toSubmodule (1, u) hw) h hv
        have hg : ρ (g, 1) (ρ (1, h) v) ∈ S.toSubmodule :=
          h₁.apply_mem_of_forall_unitary
            (fun u _ hw ↦ by simpa using S.apply_mem_toSubmodule (u, 1) hw) g hh
        rwa [Representation.prod_apply_eq] }
  invFun S := S.res uIn[m,n]
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- The unitary restriction correspondence does not change the underlying subspace. -/
@[simp]
theorem unitaryProdSubrepresentationOrderIso_apply_toSubmodule
    (h₁ : IsRationalRep (ρ.comp (MonoidHom.inl G[m] G[n])))
    (h₂ : IsRationalRep (ρ.comp (MonoidHom.inr G[m] G[n])))
    (S : Subrepresentation (ρ.comp uIn[m,n])) :
    (unitaryProdSubrepresentationOrderIso h₁ h₂ S).toSubmodule = S.toSubmodule := (rfl)

/-- The inverse correspondence is restriction of the action on the same subspace. -/
@[simp]
theorem unitaryProdSubrepresentationOrderIso_symm_apply
    (h₁ : IsRationalRep (ρ.comp (MonoidHom.inl G[m] G[n])))
    (h₂ : IsRationalRep (ρ.comp (MonoidHom.inr G[m] G[n]))) (S : Subrepresentation ρ) :
    (unitaryProdSubrepresentationOrderIso h₁ h₂).symm S = S.res uIn[m,n] := (rfl)

/-- **A representation rational on both factors is irreducible exactly when its restriction to
the product of the unitary groups is.** -/
theorem isIrreducible_comp_prodMap_toUnits_iff {X : Type*} [AddCommGroup X] [Module ℂ X]
    {τ : Representation ℂ (G[m] × G[n]) X}
    (h₁ : IsRationalRep (τ.comp (MonoidHom.inl G[m] G[n])))
    (h₂ : IsRationalRep (τ.comp (MonoidHom.inr G[m] G[n]))) :
    Representation.IsIrreducible (τ.comp uIn[m,n]) ↔ τ.IsIrreducible :=
  (unitaryProdSubrepresentationOrderIso h₁ h₂).isSimpleOrder_iff

/-- To intertwine representations rational on both factors it suffices to intertwine their
restrictions to the product of the unitary groups. -/
theorem isIntertwiningMap_comp_prodMap_toUnits_iff
    (hρ₁ : IsRationalRep (ρ.comp (MonoidHom.inl G[m] G[n])))
    (hρ₂ : IsRationalRep (ρ.comp (MonoidHom.inr G[m] G[n])))
    (hσ₁ : IsRationalRep (σ.comp (MonoidHom.inl G[m] G[n])))
    (hσ₂ : IsRationalRep (σ.comp (MonoidHom.inr G[m] G[n]))) (f : V →ₗ[ℂ] W) :
    Representation.IsIntertwiningMap (ρ.comp uIn[m,n]) (σ.comp uIn[m,n]) f ↔
      ρ.IsIntertwiningMap σ f := by
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ⟨fun u v ↦ h.isIntertwining (uIn[m,n] u) v⟩⟩
  rintro ⟨g, k⟩ v
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  have hl := hρ₁.isIntertwiningMap_of_comp_toUnits hσ₁ (φ := f)
    ⟨fun u w ↦ by simpa using h.isIntertwining (u, 1) w⟩
  have hr := hρ₂.isIntertwiningMap_of_comp_toUnits hσ₂ (φ := f)
    ⟨fun u w ↦ by simpa using h.isIntertwining (1, u) w⟩
  calc
    f (ρ (g, k) v) = f (ρ (g, 1) (ρ (1, k) v)) := by rw [ρ.prod_apply_eq]
    _ = σ (g, 1) (f (ρ (1, k) v)) := hl.isIntertwining g _
    _ = σ (g, 1) (σ (1, k) (f v)) := congrArg (σ (g, 1)) (hr.isIntertwining k v)
    _ = σ (g, k) (f v) := (σ.prod_apply_eq g k (f v)).symm

/-- For representations rational on both factors, unitary restriction preserves and reflects
isomorphism. In particular, the restrictions of distinct irreducible constituents stay distinct. -/
theorem nonempty_equiv_comp_prodMap_toUnits_iff
    (hρ₁ : IsRationalRep (ρ.comp (MonoidHom.inl G[m] G[n])))
    (hρ₂ : IsRationalRep (ρ.comp (MonoidHom.inr G[m] G[n])))
    (hσ₁ : IsRationalRep (σ.comp (MonoidHom.inl G[m] G[n])))
    (hσ₂ : IsRationalRep (σ.comp (MonoidHom.inr G[m] G[n]))) :
    Nonempty (Representation.Equiv (ρ.comp uIn[m,n]) (σ.comp uIn[m,n])) ↔
      Nonempty (ρ.Equiv σ) := by
  constructor <;> rintro ⟨e⟩
  · have h := (isIntertwiningMap_comp_prodMap_toUnits_iff hρ₁ hρ₂ hσ₁ hσ₂ _).mp
      ⟨fun g v ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v⟩
    exact ⟨.mk e.toLinearEquiv (fun g ↦ LinearMap.ext (h.isIntertwining g))⟩
  · exact ⟨.mk e.toLinearEquiv (fun g ↦ e.toIntertwiningMap.isIntertwining' (uIn[m,n] g))⟩

end TauCeti
