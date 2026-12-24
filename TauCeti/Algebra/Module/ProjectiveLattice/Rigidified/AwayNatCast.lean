/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.Algebra.Module.ProjectiveLattice.Rigidified.BaseChange

import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# Base change of rigidified lattices over `B[1/n]` along ring maps

Let `n` be a natural number, and let `f : B →+* B'` and `φ : C →+* C'` be ring maps compatible with
algebra structures `B → C` and `B' → C'`, such that `B'` embeds in `B'[1/n]`. A rigidified lattice
in `B[1/n]^ι` with a trivialization over `C` then has a base change
`TauCeti.RigidifiedLattice.awayNatCastBaseChange`, whose lattice is
`TauCeti.ProjectiveLattice.awayNatCastBaseChange`. This is `TauCeti.RigidifiedLattice.baseChange`
for the algebra structures defined by `f` and `φ`, but it is indexed by ring maps, and it is
functorial in them.

For `B = W(R)`, `C = W_h(R)` and `n = p`, with `R` a perfect ring of characteristic `p`, these are
the transition maps of the functor of rigidified Witt vector lattices.

## Main definitions

* `TauCeti.RigidifiedLattice.awayNatCastBaseChange`: base change along `f` and `φ`.
* `TauCeti.RigidifiedLattice.awayNatCastReductionMap`: the induced map between the reductions of the
  lattices.

## Main results

* `TauCeti.RigidifiedLattice.triv_awayNatCastBaseChange`,
  `TauCeti.RigidifiedLattice.triv_awayNatCastBaseChange_single`: the trivialization of the base
  change.
* `TauCeti.RigidifiedLattice.awayNatCastBaseChange_id`,
  `TauCeti.RigidifiedLattice.awayNatCastBaseChange_comp`: functoriality.
* `TauCeti.RigidifiedLattice.IsLift.awayNatCastBaseChange`,
  `TauCeti.RigidifiedLattice.awayNatCastBaseChange_op_smul`,
  `TauCeti.RigidifiedLattice.awayNatCastBaseChange_ofGL`,
  `TauCeti.RigidifiedLattice.jet_awayNatCastBaseChange`: compatibility with lifts, with the change
  of trivialization, with the rigidified lattices of invertible matrices and with jets. -/

public section

open Matrix MulOpposite
open scoped TensorProduct

namespace TauCeti.RigidifiedLattice

open ProjectiveLattice

variable {B B' B'' C C' C'' : Type*} [CommRing B] [CommRing B'] [CommRing B''] [CommRing C]
  [CommRing C'] [CommRing C''] [Algebra B C] [Algebra B' C'] [Algebra B'' C''] {n : ℕ} {ι : Type*}
  [Fintype ι] [DecidableEq ι] [FaithfulSMul B' (Localization.Away (n : B'))]

/-- The *base change* of a rigidified lattice in `B[1/n]^ι` along compatible ring maps
`f : B →+* B'` and `φ : C →+* C'`, where `n` is a nonzerodivisor of `B'`. It is
`TauCeti.RigidifiedLattice.baseChange` for the algebra structures defined by `f` and `φ`. -/
noncomputable def awayNatCastBaseChange (f : B →+* B') (φ : C →+* C')
    (h : φ.comp (algebraMap B C) = (algebraMap B' C').comp f)
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    RigidifiedLattice B' (Localization.Away (n : B')) C' ι :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := Localization.isScalarTower_awayNatCastMap n f
  haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  letI := φ.toAlgebra
  letI := (φ.comp (algebraMap B C)).toAlgebra
  haveI : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  haveI : IsScalarTower B B' C' := .of_algebraMap_eq' h
  x.baseChange B' (Localization.Away (n : B')) C' (Submonoid.powers (n : B))

variable {f : B →+* B'} {φ : C →+* C'} {h : φ.comp (algebraMap B C) = (algebraMap B' C').comp f}

/-- To prove a property of base change along `f` and `φ`, it suffices to prove it for
`TauCeti.RigidifiedLattice.baseChange` whenever `f`, `Localization.awayNatCastMap n f` and `φ` are
the structure maps of compatible algebra structures. This is the only proof that unfolds
`TauCeti.RigidifiedLattice.awayNatCastBaseChange`. -/
private theorem awayNatCastBaseChange_induction
    {P : (RigidifiedLattice B (Localization.Away (n : B)) C ι →
      RigidifiedLattice B' (Localization.Away (n : B')) C' ι) → Prop}
    (H : ∀ [Algebra B B'] [Algebra (Localization.Away (n : B)) (Localization.Away (n : B'))]
      [Algebra C C'] [Algebra B C']
      [IsScalarTower B (Localization.Away (n : B)) (Localization.Away (n : B'))]
      [IsScalarTower B C C'] [IsScalarTower B B' C']
      [IsLocalization (Algebra.algebraMapSubmonoid B' (Submonoid.powers (n : B)))
        (Localization.Away (n : B'))],
      algebraMap B B' = f → algebraMap _ _ = Localization.awayNatCastMap n f →
        algebraMap C C' = φ → P (baseChange B' _ C' (Submonoid.powers (n : B)))) :
    P (awayNatCastBaseChange f φ h) :=
  letI := f.toAlgebra
  letI := (Localization.awayNatCastMap n f).toAlgebra
  haveI := Localization.isScalarTower_awayNatCastMap n f
  haveI := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  letI := φ.toAlgebra
  letI := (φ.comp (algebraMap B C)).toAlgebra
  haveI : IsScalarTower B C C' := .of_algebraMap_eq' rfl
  haveI : IsScalarTower B B' C' := .of_algebraMap_eq' h
  H rfl rfl rfl

/-- The lattice of the base change is the base change of the lattice. -/
@[simp]
theorem lattice_awayNatCastBaseChange (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    (x.awayNatCastBaseChange f φ h).lattice = x.lattice.awayNatCastBaseChange f := by
  refine awayNatCastBaseChange_induction (P := fun T ↦ (T x).lattice = _) fun _ hK _ ↦ ?_
  have hmap : ⇑((Algebra.linearMap (Localization.Away (n : B))
      (Localization.Away (n : B'))).compLeft ι) = (Localization.awayNatCastMap n f).compLeft ι := by
    funext v i
    simp [hK]
  rw [lattice_baseChange, ← toSubmodule_inj, toSubmodule_awayNatCastBaseChange,
    toSubmodule_baseChange, hmap]

variable (f φ h) in
/-- The map from the reduction over `C` of the lattice of `x` to the reduction over `C'` of the
lattice of its base change, induced by `φ` and by the coordinatewise map `B[1/n]^ι → B'[1/n]^ι`. -/
noncomputable def awayNatCastReductionMap
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    C ⊗[B] x.lattice.toSubmodule →ₛₗ[f]
      C' ⊗[B'] (x.awayNatCastBaseChange f φ h).lattice.toSubmodule :=
  TensorProduct.map
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun b c ↦ by
        simpa [Algebra.smul_def] using congrArg (· * φ c) (RingHom.congr_fun h b) }
    (((Localization.awayNatCastSemilinearMap n f).compLeftSemilinear ι).restrict fun v hv ↦ by
      rw [lattice_awayNatCastBaseChange,
        Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap]
      exact compLeft_mem_awayNatCastBaseChange f hv)

/-- `awayNatCastReductionMap` sends `c ⊗ v` to `φ c ⊗ v'`, where `v'` is the coordinatewise image of
`v`. -/
theorem awayNatCastReductionMap_tmul
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) (c : C) (v : x.lattice.toSubmodule)
    {v' : (x.awayNatCastBaseChange f φ h).lattice.toSubmodule}
    (hv : (v' : ι → Localization.Away (n : B')) = Localization.awayNatCastMap n f ∘ v) :
    awayNatCastReductionMap f φ h x (c ⊗ₜ v) = φ c ⊗ₜ v' := by
  rw [awayNatCastReductionMap, TensorProduct.map_tmul]
  refine congrArg (φ c ⊗ₜ ·) (Subtype.ext ?_)
  rw [hv]
  ext i
  simp

/-- The trivialization of the base change of `x` sends the image under `φ` of a vector `w` to the
image of `x.triv w`. -/
theorem triv_awayNatCastBaseChange (x : RigidifiedLattice B (Localization.Away (n : B)) C ι)
    (w : ι → C) :
    (x.awayNatCastBaseChange f φ h).triv (φ ∘ w) = awayNatCastReductionMap f φ h x (x.triv w) := by
  -- The type of `awayNatCastReductionMap f φ h x` mentions `x.awayNatCastBaseChange f φ h`, which
  -- the induction principle replaces by a general `T x`. The property `P` therefore quantifies over
  -- all semilinear maps `F` into the reduction of `(T x).lattice` with the values on pure tensors
  -- given by `awayNatCastReductionMap_tmul`, which determine `F`.
  refine awayNatCastBaseChange_induction (f := f) (φ := φ) (h := h)
    (P := fun T ↦ ∀ F : C ⊗[B] x.lattice.toSubmodule →ₛₗ[f] C' ⊗[B'] (T x).lattice.toSubmodule,
      (∀ (c : C) (v : x.lattice.toSubmodule) (v' : (T x).lattice.toSubmodule),
        (v' : ι → Localization.Away (n : B')) = Localization.awayNatCastMap n f ∘ v →
          F (c ⊗ₜ v) = φ c ⊗ₜ v') → (T x).triv (φ ∘ w) = F (x.triv w))
    (fun _ hK hφ ↦ ?_) _ fun c v _ hv ↦ awayNatCastReductionMap_tmul x c v hv
  obtain ⟨Λ, e⟩ := x
  rw [baseChange_mk, ← hφ, ← hK]
  intro F hF
  rw [trivBaseChange_algebraMap_comp]
  induction e w with
  | add t t' ht ht' => rw [TensorProduct.tmul_add, map_add, map_add, ht, ht']
  | tmul c v =>
    rw [reductionBaseChangeEquiv_tmul, ← Algebra.algebraMap_eq_smul_one]
    refine (hF c v _ ?_).symm
    rw [baseChangeEquiv_tmul, one_smul]
    ext i
    simp

/-- The trivialization of the base change of `x` on the standard basis vectors. -/
theorem triv_awayNatCastBaseChange_single
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) (j : ι) :
    (x.awayNatCastBaseChange f φ h).triv (Pi.single j 1) =
      awayNatCastReductionMap f φ h x (x.triv (Pi.single j 1)) := by
  rw [← triv_awayNatCastBaseChange, map_comp_single, map_one]

/-- The image of a lift of the trivialization of `x` lifts the trivialization of its base change. -/
theorem IsLift.awayNatCastBaseChange {x : RigidifiedLattice B (Localization.Away (n : B)) C ι}
    {g : Matrix ι ι (Localization.Away (n : B))} (hg : x.IsLift g) :
    (x.awayNatCastBaseChange f φ h).IsLift (g.map (Localization.awayNatCastMap n f)) :=
  awayNatCastBaseChange_induction (P := fun T ↦ (T x).IsLift _) fun _ hK _ ↦ hK ▸ hg.baseChange

/-- Base change commutes with the change of trivialization. -/
@[simp]
theorem awayNatCastBaseChange_op_smul (γ : GL ι C)
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    (op γ • x).awayNatCastBaseChange f φ h =
      op (GeneralLinearGroup.map φ γ) • x.awayNatCastBaseChange f φ h :=
  awayNatCastBaseChange_induction (P := fun T ↦ T (op γ • x) = _ • T x) fun _ _ hφ ↦
    hφ ▸ baseChange_op_smul _ γ x

section Faithful

variable [FaithfulSMul B (Localization.Away (n : B))]

/-- Base change of the rigidified lattice of an invertible matrix over `B[1/n]`. -/
@[simp]
theorem awayNatCastBaseChange_ofGL (g : GL ι (Localization.Away (n : B))) :
    (ofGL B C g).awayNatCastBaseChange f φ h =
      ofGL B' C' (GeneralLinearGroup.map (Localization.awayNatCastMap n f) g) :=
  ext_of_isLift
    (by rw [lattice_awayNatCastBaseChange, lattice_ofGL, lattice_ofGL,
      awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard])
    (isLift_ofGL g).awayNatCastBaseChange (isLift_ofGL _)

/-- The jet of the base change of `x` is the image under `φ` of the jet of `x`. -/
theorem jet_awayNatCastBaseChange
    {x : RigidifiedLattice B (Localization.Away (n : B)) C ι} (hx : x.lattice ≤ standard B _ ι)
    (hx' : (x.awayNatCastBaseChange f φ h).lattice ≤ standard B' _ ι) :
    (x.awayNatCastBaseChange f φ h).jet hx' = (x.jet hx).map φ :=
  awayNatCastBaseChange_induction
    (P := fun T ↦ ∀ hx' : (T x).lattice ≤ standard B' _ ι, (T x).jet hx' = _)
    (fun _ _ hφ hx' ↦ hφ ▸ jet_baseChange _ hx hx') hx'

/-- Base change of the rigidified lattice of a matrix in the determinant locus. -/
theorem awayNatCastBaseChange_ofDetLocus {π : B} {N : ℕ}
    (hπ : IsUnit (algebraMap B (Localization.Away (n : B)) π))
    (hπ' : IsUnit (algebraMap B' (Localization.Away (n : B')) (f π))) (A : detLocus ι π N) :
    (ofDetLocus C hπ A).awayNatCastBaseChange f φ h =
      ofDetLocus C' hπ' ⟨(A : Matrix ι ι B).map f, map_mem_detLocus f A.property⟩ := by
  obtain ⟨g, hg⟩ := isUnit_map_of_mem_detLocus hπ A.property
  rw [ofDetLocus_eq_ofGL hg.symm, awayNatCastBaseChange_ofGL, ofDetLocus_eq_ofGL]
  ext i j
  simp [hg]

end Faithful

/-- Base change along the identities is the identity. -/
@[simp]
theorem awayNatCastBaseChange_id [FaithfulSMul B (Localization.Away (n : B))]
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    x.awayNatCastBaseChange (.id B) (.id C) rfl = x := by
  refine ext_of_triv_single (by simp) fun j ↦ ?_
  have key (t : C ⊗[B] x.lattice.toSubmodule) : (LinearEquiv.ofEq _ _ (congrArg toSubmodule
      (by simp : (x.awayNatCastBaseChange (.id B) (.id C) rfl).lattice = x.lattice))).lTensor C
        (awayNatCastReductionMap (.id B) (.id C) rfl x t) = t := by
    induction t with
    | add t t' ht ht' => rw [map_add, map_add, ht, ht']
    | tmul c v =>
      have hv : (v : ι → Localization.Away (n : B)) ∈
          (x.awayNatCastBaseChange (.id B) (.id C) rfl).lattice := by simp
      rw [awayNatCastReductionMap_tmul x c v (v' := ⟨v, hv⟩) (by simp), LinearEquiv.lTensor_tmul]
      exact congrArg _ (Subtype.ext (LinearEquiv.coe_ofEq_apply _ _))
  rw [triv_awayNatCastBaseChange_single, key]

/-- Base change along composites is the composite of base changes. -/
theorem awayNatCastBaseChange_comp [FaithfulSMul B'' (Localization.Away (n : B''))]
    (g : B' →+* B'') (ψ : C' →+* C'')
    (h' : ψ.comp (algebraMap B' C') = (algebraMap B'' C'').comp g)
    (x : RigidifiedLattice B (Localization.Away (n : B)) C ι) :
    x.awayNatCastBaseChange (g.comp f) (ψ.comp φ)
        (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, h', RingHom.comp_assoc]) =
      (x.awayNatCastBaseChange f φ h).awayNatCastBaseChange g ψ h' := by
  have hgf : (ψ.comp φ).comp (algebraMap B C) = (algebraMap B'' C'').comp (g.comp f) := by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, h', RingHom.comp_assoc]
  have hl : (x.awayNatCastBaseChange (g.comp f) (ψ.comp φ) hgf).lattice =
      ((x.awayNatCastBaseChange f φ h).awayNatCastBaseChange g ψ h').lattice := by
    simp only [lattice_awayNatCastBaseChange, ProjectiveLattice.awayNatCastBaseChange_comp]
  refine ext_of_triv_single hl fun j ↦ ?_
  have key (t : C ⊗[B] x.lattice.toSubmodule) :
      (LinearEquiv.ofEq _ _ (congrArg toSubmodule hl)).lTensor C''
          (awayNatCastReductionMap (g.comp f) (ψ.comp φ) hgf x t) =
        awayNatCastReductionMap g ψ h' _ (awayNatCastReductionMap f φ h x t) := by
    induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul c v =>
      have hv : Localization.awayNatCastMap n f ∘ v ∈ (x.awayNatCastBaseChange f φ h).lattice := by
        rw [lattice_awayNatCastBaseChange]
        exact compLeft_mem_awayNatCastBaseChange f v.property
      have hv' : Localization.awayNatCastMap n g ∘ Localization.awayNatCastMap n f ∘ v ∈
          ((x.awayNatCastBaseChange f φ h).awayNatCastBaseChange g ψ h').lattice := by
        rw [lattice_awayNatCastBaseChange]
        exact compLeft_mem_awayNatCastBaseChange g hv
      rw [awayNatCastReductionMap_tmul x c v (v' := ⟨_, hv⟩) rfl,
        awayNatCastReductionMap_tmul _ _ _ (v' := ⟨_, hv'⟩) rfl,
        awayNatCastReductionMap_tmul x c v (v' := ⟨_, hl ▸ hv'⟩)
          (by rw [Localization.awayNatCastMap_comp, RingHom.coe_comp, Function.comp_assoc]),
        LinearEquiv.lTensor_tmul]
      exact congrArg _ (Subtype.ext (LinearEquiv.coe_ofEq_apply _ _))
  rw [triv_awayNatCastBaseChange_single, key, triv_awayNatCastBaseChange_single,
    triv_awayNatCastBaseChange_single]

end TauCeti.RigidifiedLattice
