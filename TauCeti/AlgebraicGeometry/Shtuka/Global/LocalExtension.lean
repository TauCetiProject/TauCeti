/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.IsoOver

/-!
# Functors of global shtukas which act on isomorphisms over opens of the curve

Let `X` be a scheme over a finite field `k`, in the applications a smooth projective curve. Many
constructions on global shtukas are local on `X`: an isomorphism `E ⟶ F` which is only defined over
an open `U` of `X`, such as a modification at the closed points outside `U`, induces an isomorphism
over `U` between the results. Examples are base change along a morphism `S' ⟶ S`, treated here, and
the partial Frobenius, treated in
`TauCeti/AlgebraicGeometry/Shtuka/Global/PartialFrobenius/IsoOver.lean`.

For a functor `Φ` from shtukas to shtukas, a _local extension_ of `Φ` is such an action on
isomorphisms over opens. It is compatible with composition and with restriction to smaller opens,
and agrees with `Φ` on the isomorphisms defined on all of `X`. This is what is needed for `Φ` to act
on Hecke correspondences, see
`TauCeti/AlgebraicGeometry/Shtuka/Global/HeckeCorrespondence/Map.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension`: local extensions of a functor;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension.id`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension.comp`: those of the identity and of a
  composite;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension.baseChange`: that of base change;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.baseChangeId_naturality_isoOver`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.baseChangeComp_naturality_isoOver`: the comparisons for
  base change along the identity and along a composite are natural for isomorphisms over opens.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' S'' : Over (Spec (.of k))}
  {I I' I'' : Type*} [Fintype I] [Fintype I'] [Fintype I''] {m m' m'' : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {c' : I' → Fin m'} {x' : I' → (S' ⟶ Over.mk f)}
  {c'' : I'' → Fin m''} {x'' : I'' → (S'' ⟶ Over.mk f)}

/-- A **local extension** of a functor `Φ` between categories of global shtukas on `X`: an action on
isomorphisms over opens `U` of `X`, which agrees with `Φ` on restrictions of isomorphisms of shtukas
and commutes with composition and with restriction to smaller opens. -/
structure LocalExtension (Φ : GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x') where
  /-- The action on isomorphisms over `U`. -/
  map {U : X.Opens} {E F : GlobalShtuka ha c n x} (e : IsoOver U E F) :
    IsoOver U (Φ.obj E) (Φ.obj F)
  map_ofIso {E F : GlobalShtuka ha c n x} (e : E ≅ F) (U : X.Opens) :
    map (.ofIso e U) = .ofIso (Φ.mapIso e) U
  map_trans {U : X.Opens} {E F G : GlobalShtuka ha c n x} (e : IsoOver U E F)
    (e' : IsoOver U F G) : map (e.trans e') = (map e).trans (map e')
  map_mono {U U' : X.Opens} {E F : GlobalShtuka ha c n x} (e : IsoOver U E F) (h : U' ≤ U) :
    map (e.mono h) = (map e).mono h

namespace LocalExtension

attribute [simp] map_ofIso map_trans map_mono

variable {U : X.Opens} {E F : GlobalShtuka ha c n x}

section

variable {Φ : GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x'} (η : LocalExtension Φ)

variable {η} in
/-- Local extensions of `Φ` are equal if they agree on all isomorphisms over opens. -/
@[ext] theorem ext {θ : LocalExtension Φ} (h : ∀ {U : X.Opens} {E F : GlobalShtuka ha c n x}
    (e : IsoOver U E F), η.map e = θ.map e) : η = θ := by
  cases η
  cases θ
  congr
  ext : 4
  exact h _

@[simp] theorem map_refl (U : X.Opens) (E : GlobalShtuka ha c n x) :
    η.map (.refl U E) = .refl U (Φ.obj E) := by
  rw [← IsoOver.ofIso_refl, map_ofIso, Functor.mapIso_refl, IsoOver.ofIso_refl]

@[simp] theorem map_symm (e : IsoOver U E F) : η.map e.symm = (η.map e).symm := by
  refine IsoOver.ext_of_app fun j ↦ ?_
  have h : (η.map e.symm).trans (η.map e) = .refl U _ := by
    rw [← map_trans, ← map_refl]
    exact congrArg η.map (IsoOver.ext_of_app fun j ↦ by simp)
  have hj : ((η.map e.symm).app j).hom ≫ ((η.map e).app j).hom = 𝟙 _ := by
    simpa using congr(($(h).app j).hom)
  simpa using (Iso.comp_hom_eq_id _).1 hj

end

variable (ha c n x) in
/-- The identity functor acts on isomorphisms over opens by the identity. -/
protected def id : LocalExtension (𝟭 (GlobalShtuka ha c n x)) where
  map e := e
  map_ofIso _ _ := rfl
  map_trans _ _ := rfl
  map_mono _ _ := rfl

@[simp] theorem id_map (e : IsoOver U E F) : (LocalExtension.id ha n c x).map e = e := (rfl)

/-- The composite of local extensions of `Φ` and `Ψ`, as a local extension of `Φ ⋙ Ψ`. -/
protected def comp {Φ : GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x'}
    {Ψ : GlobalShtuka ha c' n x' ⥤ GlobalShtuka ha c'' n x''} (η : LocalExtension Φ)
    (θ : LocalExtension Ψ) : LocalExtension (Φ ⋙ Ψ) where
  map e := θ.map (η.map e)
  map_ofIso e U := by
    rw [map_ofIso, map_ofIso]
    exact congrArg (IsoOver.ofIso · U) (Iso.ext rfl)
  map_trans e e' := by rw [map_trans, map_trans]
  map_mono e h := by rw [map_mono, map_mono]

@[simp] theorem comp_map {Φ : GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x'}
    {Ψ : GlobalShtuka ha c' n x' ⥤ GlobalShtuka ha c'' n x''} (η : LocalExtension Φ)
    (θ : LocalExtension Ψ) (e : IsoOver U E F) : (η.comp θ).map e = θ.map (η.map e) := (rfl)

section BaseChange

variable {d : I' → Fin m} (φ : S' ⟶ S)
  (h : ∀ j, legsCompl d x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)

/-! By definition `GlobalShtuka.baseChange φ h` is `GlobalShtuka.pullback (baseChangeMap f φ) _ h`,
so the statements about `IsoOver.pullback` apply to base change. -/

/-- Base change along `φ : S' ⟶ S` acts on isomorphisms over `U` by pullback along `φ × id_X`. -/
protected def baseChange : LocalExtension (baseChange (ha := ha) (n := n) φ h) where
  map {U _ _} e := e.pullback (baseChangeMap f φ) (partialFrobenius_comp_baseChangeMap ha φ) h
    (baseChangeMap_preimage_curveOpen f φ U).ge
  map_ofIso _ _ := IsoOver.pullback_ofIso ..
  map_trans _ _ := IsoOver.pullback_trans ..
  map_mono e hU := e.pullback_mono _ _ _ _ hU hU _

/-- Base change along `φ` acts on isomorphisms over `U` by `IsoOver.pullback` along `φ × id_X`. -/
-- Not a `simp` lemma: `simp` computes the components by the two lemmas below.
theorem baseChange_map (e : IsoOver U E F) : (LocalExtension.baseChange φ h).map e =
    e.pullback (baseChangeMap f φ) (partialFrobenius_comp_baseChangeMap ha φ) h
      (baseChangeMap_preimage_curveOpen f φ U).ge := (rfl)

@[simp] theorem baseChange_map_app_hom (e : IsoOver U E F) (j : Fin (m + 1)) :
    (((LocalExtension.baseChange φ h).map e).app j).hom =
      Scheme.Hom.pullbackOpenHom _ (baseChangeMap_preimage_curveOpen f φ U).ge (e.app j).hom :=
  e.pullback_app_hom ..

@[simp] theorem baseChange_map_app_inv (e : IsoOver U E F) (j : Fin (m + 1)) :
    (((LocalExtension.baseChange φ h).map e).app j).inv =
      Scheme.Hom.pullbackOpenHom _ (baseChangeMap_preimage_curveOpen f φ U).ge (e.app j).inv :=
  e.pullback_app_inv ..

end BaseChange

end LocalExtension

section BaseChange

variable {U : X.Opens} {E F : GlobalShtuka ha c n x}

/-- The isomorphism between base change along the identity of `S`, with the same legs, and the
identity functor is natural for isomorphisms over opens of `X`. -/
theorem baseChangeId_naturality_isoOver (e : IsoOver U E F) :
    ((LocalExtension.baseChange (𝟙 S) (fun _ ↦ by simp)).map e).trans
        (.ofIso ((baseChangeId (fun _ ↦ le_rfl) ≪≫ restrictRefl).app F) U) =
      (IsoOver.ofIso ((baseChangeId (fun _ ↦ le_rfl) ≪≫ restrictRefl).app E) U).trans
        ((LocalExtension.id ha n c x).map e) := by
  rw [baseChangeId_def, LocalExtension.baseChange_map, LocalExtension.id_map]
  -- base change along `φ` is by definition pullback along `φ × id_X`, here and in the next proof
  exact pullbackIsoRestrictOfEq_naturality_isoOver (baseChangeMap_id f S) e

variable {d : I' → Fin m} {d' : I'' → Fin m} (ψ : S'' ⟶ S') (φ : S' ⟶ S)
  (h : ∀ j, legsCompl d x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (h' : ∀ j, legsCompl d' x'' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl d x' j)

/-- The isomorphism `baseChangeComp` between base change along `φ` and then along `ψ` and base
change along `ψ ≫ φ` is natural for isomorphisms over opens of `X`. -/
theorem baseChangeComp_naturality_isoOver (e : IsoOver U E F) :
    (((LocalExtension.baseChange φ h).comp (.baseChange ψ h')).map e).trans
        (.ofIso ((baseChangeComp ψ φ h h').app F) U) =
      (IsoOver.ofIso ((baseChangeComp ψ φ h h').app E) U).trans
        ((LocalExtension.baseChange (ψ ≫ φ) fun j ↦
          ((h' j).trans ((baseChangeMap f ψ).preimage_mono (h j))).trans_eq
            (by rw [baseChangeMap_comp, Scheme.Hom.comp_preimage])).map e) := by
  rw [baseChangeComp_def, LocalExtension.comp_map, LocalExtension.baseChange_map,
    LocalExtension.baseChange_map, LocalExtension.baseChange_map]
  exact pullbackCompIsoOfEq_naturality_isoOver (baseChangeMap_comp f ψ φ).symm h h' _ _ e

end BaseChange

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
