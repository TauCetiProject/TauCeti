/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.HomotopyCategory

/-!
# Transport of homogeneous morphisms

The following linear transport is used when the vertices and degrees of dg-nerve
coherences are propositionally equal. It preserves closed degree-zero morphisms, on which it
restricts to `TauCeti.dgCyclesCast`.
-/

public section

namespace TauCeti

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]

/-- Transport of a homogeneous morphism along equalities of its source, target and degree. -/
noncomputable def dgCast {X X' Y Y' : C} {d d' : ℤ} (hX : X = X') (hY : Y = Y')
    (hd : d = d') : DGHom R d X Y →ₗ[R] DGHom R d' X' Y' := by
  subst hX hY hd
  exact LinearMap.id

/-- Equality after transport is heterogeneous equality before transport. -/
theorem dgCast_eq_iff_heq {X X' Y Y' : C} {d d' : ℤ} (hX : X = X') (hY : Y = Y')
    (hd : d = d') (f : DGHom R d X Y) (g : DGHom R d' X' Y') :
    dgCast hX hY hd f = g ↔ f ≍ g := by
  subst hX hY hd
  exact heq_iff_eq.symm

/-- Transport preserves the underlying homogeneous morphism up to heterogeneous equality. -/
theorem dgCast_heq {X X' Y Y' : C} {d d' : ℤ} (hX : X = X') (hY : Y = Y') (hd : d = d')
    (f : DGHom R d X Y) : dgCast hX hY hd f ≍ f :=
  ((dgCast_eq_iff_heq hX hY hd f _).1 rfl).symm

/-- Zero morphisms between equal objects are heterogeneously equal. -/
theorem dgHom_zero_heq_zero {X X' Y Y' : C} {d : ℤ} (hX : X = X') (hY : Y = Y') :
    (0 : DGHom R d X Y) ≍ (0 : DGHom R d X' Y') := by
  subst hX hY
  rfl

/-- Transport along object equalities commutes with the dg differential. -/
@[simp]
theorem dgDifferential_dgCast {X X' Y Y' : C} {d : ℤ} (hX : X = X') (hY : Y = Y')
    (f : DGHom R d X Y) :
    dgDifferential R d (dgCast hX hY rfl f) = dgCast hX hY rfl (dgDifferential R d f) := by
  subst hX hY
  rfl

/-- Transport which only changes the degree is the degree transport `castDeg`, which is the
simp normal form. -/
@[simp]
theorem dgCast_rfl_rfl {X Y : C} {d d' : ℤ} (hd : d = d') (f : DGHom R d X Y) :
    dgCast rfl rfl hd f = castDeg R hd f := by
  subst hd
  exact (castDeg_self R rfl f).symm

/-- Transport along identity equalities is the identity. This follows by `simp` from
`dgCast_rfl_rfl` and `castDeg_self`. -/
theorem dgCast_rfl {X Y : C} {d : ℤ} (f : DGHom R d X Y) : dgCast rfl rfl rfl f = f :=
  (rfl)

/-- Transport of the objects commutes with composition of homogeneous morphisms. -/
@[simp]
theorem dgComp_dgCast {X X' Y Y' Z Z' : C} {p q r : ℤ} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') (f : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = r) :
    dgComp R (dgCast hX hY rfl f) (dgCast hY hZ rfl g) h =
      dgCast hX hZ rfl (dgComp R f g h) := by
  subst hX hY hZ
  rfl

/-- Composition of heterogeneously equal homogeneous morphisms. -/
theorem dgComp_heq {X X' Y Y' Z Z' : C} {p q r : ℤ} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') {f : DGHom R p X Y} {f' : DGHom R p X' Y'}
    {g : DGHom R q Y Z} {g' : DGHom R q Y' Z'} (hf : f ≍ f') (hg : g ≍ g')
    (e : p + q = r) : dgComp R f g e ≍ dgComp R f' g' e := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Two successive transports are the transport along the composite equalities. -/
@[simp]
theorem dgCast_dgCast {X X' X'' Y Y' Y'' : C} {d d' d'' : ℤ} (hX : X = X')
    (hY : Y = Y') (hd : d = d') (hX' : X' = X'') (hY' : Y' = Y'') (hd' : d' = d'')
    (f : DGHom R d X Y) :
    dgCast hX' hY' hd' (dgCast hX hY hd f) =
      dgCast (hX.trans hX') (hY.trans hY') (hd.trans hd') f := by
  subst hX hY hd hX' hY' hd'
  rfl

/-- A degree transport followed by a transport is a single transport. -/
@[simp]
theorem dgCast_castDeg {X X' Y Y' : C} {d d' d'' : ℤ} (hX : X = X') (hY : Y = Y')
    (hd : d = d') (hd' : d' = d'') (f : DGHom R d X Y) :
    dgCast hX hY hd' (castDeg R hd f) = dgCast hX hY (hd.trans hd') f := by
  rw [← dgCast_rfl_rfl, dgCast_dgCast]

/-- A transport followed by a degree transport is a single transport. -/
@[simp]
theorem castDeg_dgCast {X X' Y Y' : C} {d d' d'' : ℤ} (hX : X = X') (hY : Y = Y')
    (hd : d = d') (hd' : d' = d'') (f : DGHom R d X Y) :
    castDeg R hd' (dgCast hX hY hd f) = dgCast hX hY (hd.trans hd') f := by
  rw [← dgCast_rfl_rfl, dgCast_dgCast]

/-- Transport of homogeneous morphisms is injective. -/
theorem dgCast_injective {X X' Y Y' : C} {d d' : ℤ} (hX : X = X') (hY : Y = Y')
    (hd : d = d') : Function.Injective (dgCast (R := R) hX hY hd) := by
  subst hX hY hd
  exact fun _ _ h ↦ h

/-- Transport of a closed degree-zero morphism along equalities of its source and target. -/
noncomputable def dgCyclesCast {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') :
    dgCycles R X Y →ₗ[R] dgCycles R X' Y' :=
  (dgCast hX hY rfl).restrict fun f hf ↦ by
    rw [mem_dgCycles] at hf ⊢
    rw [dgDifferential_dgCast, hf, map_zero]

/-- The underlying morphism of a transported closed morphism is the transported underlying
morphism. -/
@[simp]
theorem dgCyclesCast_val {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') (f : dgCycles R X Y) :
    (dgCyclesCast hX hY f).val = dgCast hX hY rfl f.val :=
  (rfl)

/-- Transport of closed morphisms along identity equalities is the identity. -/
@[simp]
theorem dgCyclesCast_rfl {X Y : C} (f : dgCycles R X Y) : dgCyclesCast rfl rfl f = f :=
  (rfl)

/-- Transport of a closed morphism preserves its underlying morphism up to heterogeneous
equality. -/
theorem dgCyclesCast_val_heq {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    (f : dgCycles R X Y) : (dgCyclesCast hX hY f).val ≍ f.val := by
  rw [dgCyclesCast_val]
  exact dgCast_heq hX hY rfl f.val

end TauCeti
