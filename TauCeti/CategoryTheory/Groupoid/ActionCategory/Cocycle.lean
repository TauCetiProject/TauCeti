/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic

/-!
# Non-abelian 1-cocycles on action groupoids and word transport

A *1-cocycle* for `G` acting on `X` with values in a group `H` is `B : G → X → H` satisfying
`B (g₁ * g₂) x = B g₁ (g₂ • x) * B g₂ x`, giving `ActionCategory G X ⥤ SingleObj H`
(`IsActionCocycle.toFunctor`). Word transport along `(T, B)` factors through
`(X → H) ⋊[mulAutArrow] Equiv.Perm X` and descends to quotients `FreeGroup ι →* G` (`PresentedGroup`
and `Multiplicative (ι →₀ ℤ)`), and agrees with local partial-homeomorphism transport on a
nonempty open common domain on irreducible spaces.
-/

public section

open CategoryTheory MulAction

namespace TauCeti

section Cocycle

variable {G X H : Type*}

/-- A group-valued 1-cocycle on a multiplicative action:
`B (g₁ * g₂) x = B g₁ (g₂ • x) * B g₂ x`. -/
@[expose] def IsActionCocycle [Mul G] [SMul G X] [Mul H] (B : G → X → H) : Prop :=
  ∀ (g₁ g₂ : G) (x : X), B (g₁ * g₂) x = B g₁ (g₂ • x) * B g₂ x

namespace IsActionCocycle

/-- An action 1-cocycle evaluates to `1` at the identity element. -/
theorem map_one [Monoid G] [MulAction G X] [Group H] {B : G → X → H}
    (hB : IsActionCocycle B) (x : X) : B 1 x = 1 := by
  simpa only [one_mul, one_smul, left_eq_mul] using hB 1 1 x

section Group

variable [Group G] [MulAction G X] [Group H] {B : G → X → H} (hB : IsActionCocycle B)

include hB

/-- An action 1-cocycle evaluates at `g⁻¹` by inverting at `g⁻¹ • x`. -/
theorem map_inv (g : G) (x : X) : B g⁻¹ x = (B g (g⁻¹ • x))⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by rw [← hB g g⁻¹ x, mul_inv_cancel, hB.map_one]

/-- Evaluating at `g⁻¹` on `g • x` inverts `B g x`. -/
theorem map_inv_smul (g : G) (x : X) : B g⁻¹ (g • x) = (B g x)⁻¹ := by
  rw [hB.map_inv, inv_smul_smul]

/-- The functor `ActionCategory G X ⥤ SingleObj H` associated with an action 1-cocycle. -/
def toFunctor : ActionCategory G X ⥤ SingleObj H where
  obj _ := SingleObj.star H
  map {a _} f := B f.hom a.back
  map_id a := hB.map_one a.back
  map_comp {a b _} f g := by
    have hf : f.hom • a.back = b.back := f.map_val
    rw [ActionCategory.comp_hom, SingleObj.comp_as_mul, ← hf]; exact hB g.hom f.hom a.back

@[simp] theorem toFunctor_obj (a : ActionCategory G X) :
    hB.toFunctor.obj a = SingleObj.star H := (rfl)

@[simp] theorem toFunctor_map {a b : ActionCategory G X} (f : a ⟶ b) :
    hB.toFunctor.map f = B f.hom a.back := (rfl)

/-- Pull back an action 1-cocycle along an equivariant map over a monoid homomorphism. -/
theorem comp {G' X' : Type*} [Group G'] [MulAction G' X'] (φ : G' →* G) (f : X' →ₑ[φ] X) :
    IsActionCocycle (fun g x ↦ B (φ g) (f x)) := fun g₁ g₂ x ↦ by
  dsimp only; rw [map_mul, map_smulₛₗ, hB]

end Group
end IsActionCocycle

/-- Act on a cocycle `B` by a gauge `γ : X → H`: `γ (g • x) * B g x * (γ x)⁻¹`. -/
@[expose] def gaugeCocycle [SMul G X] [Group H] (γ : X → H) (B : G → X → H) (g : G) (x : X) : H :=
  γ (g • x) * B g x * (γ x)⁻¹

@[simp] theorem gaugeCocycle_one [SMul G X] [Group H] (B : G → X → H) :
    gaugeCocycle (1 : X → H) B = B := by ext g x; simp [gaugeCocycle]

@[simp] theorem gaugeCocycle_mul [Group G] [MulAction G X] [Group H] (γ₂ γ₁ : X → H)
    (B : G → X → H) :
    gaugeCocycle γ₂ (gaugeCocycle γ₁ B) = gaugeCocycle (fun x ↦ γ₂ x * γ₁ x) B := by
  ext g x; simp [gaugeCocycle, mul_assoc]

/-- Gauging preserves the action 1-cocycle condition. -/
theorem IsActionCocycle.gauge [Group G] [MulAction G X] [Group H]
    {B : G → X → H} (hB : IsActionCocycle B) (γ : X → H) :
    IsActionCocycle (gaugeCocycle γ B) := fun g₁ g₂ x ↦ by
  simp only [gaugeCocycle, hB g₁ g₂ x, mul_smul, mul_assoc, inv_mul_cancel_left]

end Cocycle

section FreeWord

variable {ι X H : Type*} [Group H] (T : ι → Equiv.Perm X) (B : ι → X → H)

/-- The semidirect-product homomorphism encoding transport along words in `FreeGroup ι`. -/
@[expose] noncomputable def generatorSemidirectHom :
    FreeGroup ι →* (X → H) ⋊[mulAutArrow] Equiv.Perm X :=
  FreeGroup.lift fun i ↦ ⟨fun b ↦ B i ((T i)⁻¹ b), T i⟩

@[simp] theorem generatorSemidirectHom_right (w : FreeGroup ι) :
    (generatorSemidirectHom T B w).right = FreeGroup.lift T w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp (generatorSemidirectHom T B))
      (FreeGroup.lift T) fun i ↦ by simp [generatorSemidirectHom]) w

/-- Transport along a free-group word `w`, starting at `x`. -/
@[expose] noncomputable def freeWordTransport (w : FreeGroup ι) (x : X) : H :=
  (generatorSemidirectHom T B w).left (FreeGroup.lift T w x)

@[simp] theorem freeWordTransport_one (x : X) : freeWordTransport T B 1 x = 1 := by
  simp [freeWordTransport]

@[simp]
theorem freeWordTransport_of (i : ι) (x : X) :
    freeWordTransport T B (FreeGroup.of i) x = B i x := by
  rw [freeWordTransport, generatorSemidirectHom, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  dsimp only; rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

@[simp]
theorem freeWordTransport_of_inv (i : ι) (x : X) :
    freeWordTransport T B (FreeGroup.of i)⁻¹ x = (B i ((T i)⁻¹ x))⁻¹ := by
  rw [freeWordTransport, map_inv, map_inv, generatorSemidirectHom, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, SemidirectProduct.inv_left,
    mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def, inv_inv, Pi.inv_apply,
    ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Concatenation rule for free-group word transport. -/
theorem freeWordTransport_mul (w₁ w₂ : FreeGroup ι) (x : X) :
    freeWordTransport T B (w₁ * w₂) x =
      freeWordTransport T B w₁ (FreeGroup.lift T w₂ x) * freeWordTransport T B w₂ x := by
  simp only [freeWordTransport, map_mul, SemidirectProduct.mul_left, Pi.mul_apply,
    mulAutArrow_apply_apply_eq_apply_inv_smul, generatorSemidirectHom_right, Equiv.Perm.smul_def,
    Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (FreeGroup.lift T w₁)⁻¹, inv_mul_cancel,
    Equiv.Perm.one_apply]

/-- Inversion rule for free-group word transport. -/
theorem freeWordTransport_inv (w : FreeGroup ι) (x : X) :
    freeWordTransport T B w⁻¹ x = (freeWordTransport T B w ((FreeGroup.lift T w)⁻¹ x))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := freeWordTransport_mul T B w w⁻¹ x
  rw [mul_inv_cancel, freeWordTransport_one, map_inv] at h
  exact h.symm

end FreeWord

section QuotientDescent

variable {ι G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- An action 1-cocycle on `G` evaluated at `q w` equals `freeWordTransport` of its generators. -/
theorem isActionCocycle_comp_eq_freeWordTransport (q : FreeGroup ι →* G)
    {B : ι → X → H} {C : G → X → H} (hC : IsActionCocycle C)
    (hgen : ∀ i x, C (q (FreeGroup.of i)) x = B i x) (w : FreeGroup ι) (x : X) :
    C (q w) x = freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w x := by
  let T : ι → Equiv.Perm X := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  have hact : FreeGroup.lift T = (MulAction.toPermHom G X).comp q :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  induction w using FreeGroup.induction_on generalizing x with
  | one => simpa using hC.map_one x
  | of i => rw [hgen i x, freeWordTransport_of]
  | inv_of i => rw [map_inv, hC.map_inv, freeWordTransport_of_inv, hgen]; rfl
  | mul w₁ w₂ ih₁ ih₂ => rw [map_mul, hC, freeWordTransport_mul, ih₁, ih₂, hact]; rfl

/-- Two words with the same image in `G` yield equal transport whenever a cocycle extends `B`. -/
theorem freeWordTransport_eq_of_eq_on_quotient (q : FreeGroup ι →* G) {B : ι → X → H}
    {C : G → X → H} (hC : IsActionCocycle C) (hgen : ∀ i x, C (q (FreeGroup.of i)) x = B i x)
    {w₁ w₂ : FreeGroup ι} (hw : q w₁ = q w₂) (x : X) :
    freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w₁ x =
      freeWordTransport (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B w₂ x := by
  rw [← isActionCocycle_comp_eq_freeWordTransport q hC hgen w₁ x, hw,
    isActionCocycle_comp_eq_freeWordTransport q hC hgen w₂ x]

private theorem mem_ker_generatorSemidirectHom_iff (T : ι → Equiv.Perm X) (B : ι → X → H)
    (r : FreeGroup ι) :
    r ∈ (generatorSemidirectHom T B).ker ↔
      FreeGroup.lift T r = 1 ∧ ∀ x : X, freeWordTransport T B r x = 1 := by
  rw [MonoidHom.mem_ker, SemidirectProduct.ext_iff]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hT, hB⟩ ↦ ⟨funext fun x ↦ ?_, ?_⟩⟩
  · have hT := (generatorSemidirectHom_right T B r).symm.trans hr
    exact ⟨hT, fun x ↦ by simp [freeWordTransport, hT, hl]⟩
  · simpa [freeWordTransport, hT] using hB x
  · exact (generatorSemidirectHom_right T B r).trans hT

/-- An action 1-cocycle on a quotient `G` of `FreeGroup ι` extending `B` exists uniquely iff
`q.ker ≤ (generatorSemidirectHom T B).ker`, where `T i = toPerm (q (of i))`. -/
theorem existsUnique_isActionCocycle_of_surjective (q : FreeGroup ι →* G)
    (hq : Function.Surjective q) (B : ι → X → H) :
    (∃! C : G → X → H, IsActionCocycle C ∧ ∀ i x, C (q (FreeGroup.of i)) x = B i x) ↔
      q.ker ≤ (generatorSemidirectHom (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B).ker := by
  let T : ι → Equiv.Perm X := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  have hact : FreeGroup.lift T = (MulAction.toPermHom G X).comp q :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  refine ⟨fun ⟨C, ⟨hC, hgen⟩, _⟩ r hr ↦ ?_, fun hker ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hr
    exact (mem_ker_generatorSemidirectHom_iff T B r).mpr
      ⟨by rw [hact, MonoidHom.comp_apply, hr, map_one], fun x ↦ by
        rw [← isActionCocycle_comp_eq_freeWordTransport q hC hgen r x, hr, hC.map_one]⟩
  · let ψ := (QuotientGroup.lift q.ker (generatorSemidirectHom T B) fun _ h ↦ hker h).comp
      (QuotientGroup.quotientKerEquivOfSurjective q hq).symm.toMonoidHom
    have hψ (w : FreeGroup ι) : ψ (q w) = generatorSemidirectHom T B w := by
      have hqmk : (QuotientGroup.quotientKerEquivOfSurjective q hq).symm (q w) =
          QuotientGroup.mk w :=
        (QuotientGroup.quotientKerEquivOfSurjective q hq).symm_apply_eq.mpr rfl
      simp [ψ, hqmk]
    refine ⟨fun g x ↦ (ψ g).left (g • x), ⟨fun g₁ g₂ x ↦ ?_, fun i x ↦ ?_⟩,
      fun C' ⟨hC', hgen'⟩ ↦ ?_⟩
    · rcases hq g₁ with ⟨w₁, rfl⟩; rcases hq g₂ with ⟨w₂, rfl⟩
      simpa only [← map_mul, hψ, freeWordTransport, hact, MonoidHom.comp_apply,
        MulAction.toPermHom_apply, MulAction.toPerm_apply] using freeWordTransport_mul T B w₁ w₂ x
    · simpa only [freeWordTransport, hact, MonoidHom.comp_apply, MulAction.toPermHom_apply,
        MulAction.toPerm_apply, hψ] using freeWordTransport_of T B i x
    · ext g x; rcases hq g with ⟨w, rfl⟩
      have h1 := isActionCocycle_comp_eq_freeWordTransport q hC' hgen' w x
      rw [show (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) = T from rfl] at h1
      simpa only [freeWordTransport, hact, MonoidHom.comp_apply, MulAction.toPermHom_apply,
        MulAction.toPerm_apply, hψ] using h1

/-- An action 1-cocycle on `PresentedGroup rels` extending generator values exists uniquely iff
every relator word has trivial transport. -/
theorem existsUnique_isActionCocycle_presentedGroup_iff {rels : Set (FreeGroup ι)}
    [MulAction (PresentedGroup rels) X] (B : ι → X → H) :
    (∃! C : PresentedGroup rels → X → H,
        IsActionCocycle C ∧ ∀ i x, C (PresentedGroup.of i) x = B i x) ↔
      ∀ r ∈ rels, ∀ x : X, freeWordTransport
        (fun i ↦ MulAction.toPerm (PresentedGroup.of (rels := rels) i)) B r x = 1 := by
  let q := PresentedGroup.mk rels
  let T : ι → Equiv.Perm X := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  have hact : FreeGroup.lift T = (MulAction.toPermHom (PresentedGroup rels) X).comp q :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  have hker : q.ker = Subgroup.normalClosure rels := QuotientGroup.ker_mk' _
  have hgen_iff (C : PresentedGroup rels → X → H) :
      (∀ i x, C (PresentedGroup.of i) x = B i x) ↔
        ∀ i x, C (q (FreeGroup.of i)) x = B i x := Iff.rfl
  simp_rw [hgen_iff]
  rw [existsUnique_isActionCocycle_of_surjective q QuotientGroup.mk_surjective B, hker]
  refine ⟨fun h r hr x ↦ ((mem_ker_generatorSemidirectHom_iff T B r).mp
      (h (Subgroup.subset_normalClosure hr))).2 x, fun h ↦ Subgroup.normalClosure_le_normal
      fun r hr ↦ (mem_ker_generatorSemidirectHom_iff T B r).mpr ⟨?_, h r hr⟩⟩
  rw [hact, MonoidHom.comp_apply, PresentedGroup.mk_eq_one_iff.mpr
    (Subgroup.subset_normalClosure hr), map_one]

/-- Equivalence between `FreeCommGroup ι` and `Multiplicative (ι →₀ ℤ)`. -/
noncomputable def freeCommEquivFinsupp (ι : Type*) : FreeCommGroup ι ≃* Multiplicative (ι →₀ ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (AddEquiv.toMultiplicative (FreeAddCommGroup.equivFinsupp ι))

@[simp]
theorem freeCommEquivFinsupp_of (i : ι) :
    freeCommEquivFinsupp ι (FreeCommGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) := by
  simp [freeCommEquivFinsupp]

/-- The displacement vector in `Multiplicative (ι →₀ ℤ)` of a word in `FreeGroup ι`. -/
noncomputable def wordDisp {ι : Type*} : FreeGroup ι →* Multiplicative (ι →₀ ℤ) :=
  (freeCommEquivFinsupp ι).toMonoidHom.comp Group.Abelianization.of

@[simp]
theorem wordDisp_of (i : ι) :
    wordDisp (FreeGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) :=
  freeCommEquivFinsupp_of i

theorem wordDisp_surjective {ι : Type*} : Function.Surjective (wordDisp (ι := ι)) :=
  (freeCommEquivFinsupp ι).surjective.comp (QuotientGroup.mk'_surjective (commutator (FreeGroup ι)))

private theorem commutator_le_ker_of_commute {K : Type*} [Group K] (φ : FreeGroup ι →* K)
    (hφ : ∀ i j, Commute (φ (FreeGroup.of i)) (φ (FreeGroup.of j))) :
    commutator (FreeGroup ι) ≤ φ.ker := by
  have hgen (j : ι) (x : FreeGroup ι) : Commute (φ x) (φ (FreeGroup.of j)) := by
    induction x using FreeGroup.induction_on with
    | one => simp | of i => exact hφ i j | inv_of i => simpa using (hφ i j).inv_left
    | mul _ _ ih₁ ih₂ => simpa only [map_mul] using ih₁.mul_left ih₂
  have hcomm (x y : FreeGroup ι) : Commute (φ x) (φ y) := by
    induction y using FreeGroup.induction_on with
    | one => simp | of j => exact hgen j x | inv_of j => simpa using (hgen j x).inv_right
    | mul _ _ ih₁ ih₂ => simpa only [map_mul] using ih₁.mul_right ih₂
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨p, q, rfl⟩; simp [MonoidHom.mem_ker, commutatorElement_def, (hcomm p q).eq]

private theorem wordDisp_ker {ι : Type*} : (wordDisp (ι := ι)).ker = commutator (FreeGroup ι) := by
  ext w
  rw [MonoidHom.mem_ker, ← Group.Abelianization.ker_of (G := FreeGroup ι), MonoidHom.mem_ker]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (freeCommEquivFinsupp ι).symm (wordDisp w) = 1 := by rw [h, map_one]
    exact (@MulEquiv.symm_apply_apply (FreeCommGroup ι) _ _ _
      (freeCommEquivFinsupp ι) (Group.Abelianization.of w)).symm.trans h1
  · exact (congrArg (freeCommEquivFinsupp ι)
      (h : (Group.Abelianization.of w : FreeCommGroup ι) = 1)).trans (map_one _)

private theorem commutator_le_ker_generatorSemidirectHom_iff
    {ι X H : Type*} [Group H] (T : ι → Equiv.Perm X) (hT : ∀ i j, T i * T j = T j * T i)
    (B : ι → X → H) :
    commutator (FreeGroup ι) ≤ (generatorSemidirectHom T B).ker ↔
      ∀ i j x, B j (T i x) * B i x = B i (T j x) * B j x := by
  let φ := generatorSemidirectHom T B
  refine ⟨fun h i j x ↦ ?_, fun hB ↦ commutator_le_ker_of_commute φ fun i j ↦ ?_⟩
  · have hmem : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈ φ.ker :=
      h (commutator_eq_closure (FreeGroup ι) ▸ Subgroup.subset_closure ⟨_, _, rfl⟩)
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hmem
    have hleft := congrArg (fun p : (X → H) ⋊[mulAutArrow] Equiv.Perm X ↦ p.left (T i (T j x))) hmem
    simp only [φ, generatorSemidirectHom, FreeGroup.lift_apply_of, SemidirectProduct.mul_left,
      Pi.mul_apply, mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def,
      ← Equiv.Perm.mul_apply] at hleft
    rw [inv_mul_cancel_left, inv_mul_cancel, Equiv.Perm.one_apply, hT i j, inv_mul_cancel_left,
      inv_mul_cancel, Equiv.Perm.one_apply] at hleft
    exact hleft.symm
  · ext x
    · simp only [φ, generatorSemidirectHom, FreeGroup.lift_apply_of, SemidirectProduct.mul_left,
        Pi.mul_apply, mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def]
      have hcomm : (T j)⁻¹ ((T i)⁻¹ x) = (T i)⁻¹ ((T j)⁻¹ x) := by
        simpa [mul_inv_rev] using congrArg (fun p : Equiv.Perm X ↦ (p⁻¹ : Equiv.Perm X) x) (hT i j)
      have hsq := hB i j ((T j)⁻¹ ((T i)⁻¹ x))
      have hid1 : T i ((T j)⁻¹ ((T i)⁻¹ x)) = (T j)⁻¹ x := by
        rw [hcomm, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have hid2 : T j ((T j)⁻¹ ((T i)⁻¹ x)) = (T i)⁻¹ x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [hid1, hid2] at hsq; rw [← hcomm]; exact hsq.symm
    · exact congrArg (· x) (hT i j)

/-- An action 1-cocycle for `Multiplicative (ι →₀ ℤ)` extending generator values `B` exists uniquely
iff `B` satisfies the commuting square relations. -/
theorem existsUnique_isActionCocycle_finsupp_iff [MulAction (Multiplicative (ι →₀ ℤ)) X]
    (B : ι → X → H) :
    (∃! C : Multiplicative (ι →₀ ℤ) → X → H,
        IsActionCocycle C ∧ ∀ i x, C (.ofAdd (Finsupp.single i 1)) x = B i x) ↔
      ∀ i j x, B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • x) * B i x =
        B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • x) * B j x := by
  let T : ι → Equiv.Perm X :=
    fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)))
  have hT (i j : ι) : T i * T j = T j * T i := by
    ext x; simp only [T, Equiv.Perm.coe_mul, Function.comp_apply, MulAction.toPerm_apply,
      ← mul_smul, ← ofAdd_add]; rw [add_comm]
  have hgen_iff (C : Multiplicative (ι →₀ ℤ) → X → H) :
      (∀ i x, C (.ofAdd (Finsupp.single i 1)) x = B i x) ↔
        ∀ i x, C (wordDisp (FreeGroup.of i)) x = B i x := by simp_rw [wordDisp_of]
  simp_rw [hgen_iff]
  rw [existsUnique_isActionCocycle_of_surjective wordDisp wordDisp_surjective B, wordDisp_ker]
  rw [show (fun i ↦ MulAction.toPerm (wordDisp (FreeGroup.of i))) = T by
    funext i; simp [T]]
  exact commutator_le_ker_generatorSemidirectHom_iff T hT B

end QuotientDescent

section PartialPath

variable {ι X H : Type*} [Group H] [TopologicalSpace X]

/-- Composite open partial homeomorphism along a list of signed generators (right-to-left). -/
@[expose] def pathOpenPartialHomeomorph (T : ι → OpenPartialHomeomorph X X) :
    List (ι × Bool) → OpenPartialHomeomorph X X
  | [] => OpenPartialHomeomorph.refl X
  | s :: L => (pathOpenPartialHomeomorph T L).trans (cond s.2 (T s.1) (T s.1).symm)

/-- Transport along a list of signed generators using open partial homeomorphisms. -/
@[expose] def partialWordTransport (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H) :
    List (ι × Bool) → X → H
  | [] => fun _ ↦ 1
  | s :: L => fun x ↦
      cond s.2 (B s.1 (pathOpenPartialHomeomorph T L x))
        (B s.1 ((T s.1).symm (pathOpenPartialHomeomorph T L x)))⁻¹ *
        partialWordTransport T B L x

/-- Agreement with a global permutation family on the common path domain. -/
theorem partialWordTransport_eq_freeWordTransport (T : ι → OpenPartialHomeomorph X X)
    (Tglob : ι → Equiv.Perm X) (B : ι → X → H)
    (hT : ∀ i, ∀ x ∈ (T i).source, T i x = Tglob i x)
    (hTinv : ∀ i, ∀ y ∈ (T i).target, (T i).symm y = (Tglob i)⁻¹ y)
    (w : List (ι × Bool)) {x : X} (hx : x ∈ (pathOpenPartialHomeomorph T w).source) :
    pathOpenPartialHomeomorph T w x = FreeGroup.lift Tglob (FreeGroup.mk w) x ∧
      partialWordTransport T B w x = freeWordTransport Tglob B (FreeGroup.mk w) x := by
  induction w with
  | nil =>
    have hnil : FreeGroup.mk ([] : List (ι × Bool)) = 1 := rfl
    simp [pathOpenPartialHomeomorph, partialWordTransport, hnil]
  | cons s L ih =>
    rw [pathOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source] at hx
    obtain ⟨ihP, ihB⟩ := ih hx.1
    have hxs := hx.2
    have hmk : FreeGroup.mk (s :: L) = FreeGroup.mk [s] * FreeGroup.mk L := rfl
    rcases s with ⟨i, b⟩
    dsimp only [pathOpenPartialHomeomorph, partialWordTransport] at hxs ⊢
    cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hxs ⊢
    · refine ⟨by rw [OpenPartialHomeomorph.trans_apply, hmk, map_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, hTinv i _ hxs, ihP]; rfl,
        by rw [hmk, freeWordTransport_mul, FreeGroup.mk_eq_inv_of, freeWordTransport_of_inv,
          hTinv i _ hxs, ← ihP, ← ihB]⟩
    · refine ⟨by rw [OpenPartialHomeomorph.trans_apply, hmk, map_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, hT i _ hxs, ihP]; rfl,
        by rw [hmk, freeWordTransport_mul, FreeGroup.mk_eq_of, freeWordTransport_of,
          ← ihP, ← ihB]⟩

/-- Common domain of a finite family of path maps. -/
@[expose] def commonPathDomain (T : ι → OpenPartialHomeomorph X X)
    (S : Finset (List (ι × Bool))) : Set X :=
  ⋂ w ∈ S, (pathOpenPartialHomeomorph T w).source

@[simp] theorem mem_commonPathDomain {T : ι → OpenPartialHomeomorph X X}
    {S : Finset (List (ι × Bool))} {x : X} :
    x ∈ commonPathDomain T S ↔ ∀ w ∈ S, x ∈ (pathOpenPartialHomeomorph T w).source :=
  Set.mem_iInter₂

theorem isOpen_commonPathDomain (T : ι → OpenPartialHomeomorph X X)
    (S : Finset (List (ι × Bool))) : IsOpen (commonPathDomain T S) :=
  isOpen_biInter_finset fun w _ ↦ (pathOpenPartialHomeomorph T w).open_source

theorem nonempty_pathOpenPartialHomeomorph_source [IrreducibleSpace X]
    (T : ι → OpenPartialHomeomorph X X) (hT : ∀ i, (T i).source.Nonempty)
    (w : List (ι × Bool)) : (pathOpenPartialHomeomorph T w).source.Nonempty := by
  induction w with
  | nil => simp [pathOpenPartialHomeomorph]
  | cons s L ih =>
    have hs : (cond s.2 (T s.1) (T s.1).symm).source.Nonempty := by
      cases hs2 : s.2
      · obtain ⟨x, hx⟩ := hT s.1; exact ⟨T s.1 x, by simpa [hs2] using (T s.1).map_source hx⟩
      · simpa [hs2] using hT s.1
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter (pathOpenPartialHomeomorph T L).open_target
      (cond s.2 (T s.1) (T s.1).symm).open_source
      ⟨_, (pathOpenPartialHomeomorph T L).map_source hz⟩ hs
    rw [pathOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source'']
    exact ⟨_, ⟨y, hy, rfl⟩⟩

theorem nonempty_commonPathDomain [IrreducibleSpace X]
    (T : ι → OpenPartialHomeomorph X X) (hT : ∀ i, (T i).source.Nonempty)
    (S : Finset (List (ι × Bool))) : (commonPathDomain T S).Nonempty := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [commonPathDomain]
  | insert w S _ ih =>
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter (pathOpenPartialHomeomorph T w).open_source
      (isOpen_commonPathDomain T S) (nonempty_pathOpenPartialHomeomorph_source T hT w) ih
    exact ⟨x, mem_commonPathDomain.mpr fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hvS <;>
        [exact hx.1; exact mem_commonPathDomain.mp hx.2 v hvS]⟩

end PartialPath

end TauCeti
